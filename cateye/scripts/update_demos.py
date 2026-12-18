"""Rebuild the bundled, offline demo graphs from their Lean sources."""
import argparse
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--mathlib', action='store_true', help='Rebuild the optional mathlib demo from the installed pinned dependency')
args = parser.parse_args()

root = Path(__file__).resolve().parents[1]
# Cateye is built by the Lake package one folder up.
subprocess.run(['lake', 'exe', 'cateye', '--demos', '--output', str(root / '.cateye/demos')], cwd=root.parent, check=True)
data = json.loads((root / '.cateye/demos/graph.json').read_text())

def portable(value):
    if isinstance(value, dict):
        result = {}
        for key, item in value.items():
            if key == 'file' and isinstance(item, str):
                if '/.lake/packages/' in item:
                    item = item.split('/.lake/packages/', 1)[1]
                elif item.startswith(str(root) + '/'):
                    item = str(Path(item).relative_to(root))
                elif '/src/lean/' in item:
                    item = item.split('/src/lean/', 1)[1]
                elif Path(item).is_absolute():
                    item = Path(item).name
            result[key] = portable(item)
        return result
    if isinstance(value, list):
        return [portable(item) for item in value]
    return value

if args.mathlib:
    project = root / 'examples/mathlib'
    subprocess.run(['lake', 'exe', 'cateye', 'ProofDemos', 'ProofDemos.SchroederBernstein'], cwd=project, check=True)
    graph = json.loads((project / '.cateye/graph.json').read_text())
    if not graph['edges'] or len(graph['laws']) != 5 or any(d['status'] != 'checked' for d in graph['edges'] + graph['laws']):
        raise RuntimeError('Refusing to bundle the mathlib example: expected checked arrows and five checked laws')
    iso = next(r for r in graph['relationships'] if r['kind'] == 'isomorphism')
    if iso['status'] != 'proved' or set(iso['edges']) != {'ProofDemos.SchroederBernstein.forward', 'ProofDemos.SchroederBernstein.backward'}:
        raise RuntimeError('The mathlib isomorphism witness is missing or incomplete')
    original = next(d for law in graph['laws'] for d in law.get('supporting', [])
                    if d['name'] == 'Function.Embedding.schroeder_bernstein_of_rel')
    if not original.get('source', {}).get('code'):
        raise RuntimeError('The original mathlib proof source was not exported')
    manifest = json.loads((project / 'lake-manifest.json').read_text())
    revision = next(p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib')
    entry = {
        'id': 'schroeder-bernstein',
        'title': 'Mathlib · Schröder–Bernstein',
        'description': 'Injections between two infinite sets yield an equivalence via mathlib’s original Schröder–Bernstein proof. Objects are types; arrows are actual functions. Open the existence law to inspect the original proof.',
        'provenance': {
            'library': 'mathlib', 'version': 'v4.35.0', 'revision': revision,
            'theorem': original['name'],
            'source': 'https://github.com/leanprover-community/mathlib4/blob/' + revision + '/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean',
            'license': 'Apache-2.0', 'verified': True,
        },
        'graph': graph,
    }
    data['demos'] = [d for d in data['demos'] if d['id'] != entry['id']] + [entry]

if args.mathlib:
    subprocess.run(['lake', 'exe', 'cateye', '--theorem', 'Mathlib.Topology.MetricSpace.Contracting', 'ContractingWith.exists_fixedPoint', '--output', '.cateye/banach'], cwd=project, check=True)
    graph = json.loads((project / '.cateye/banach/graph.json').read_text())
    if len(graph['laws']) != 1 or graph.get('graphMode') != 'theoremContext' or any(d['status'] != 'checked' for d in graph['edges'] + graph['laws']):
        raise RuntimeError('Banach demo must contain the original checked theorem context')
    original = graph['laws'][0]['declaration']
    if not original.get('source', {}).get('code'):
        raise RuntimeError('Banach existence proof source is missing')
    if not graph.get('proofConstructions', {}).get('extractedCount') or any('stopped' in d.lower() for d in graph['proofConstructions']['diagnostics']):
        raise RuntimeError('Banach proof constructions were not extracted completely within the supported scope')
    if graph['relationships']:
        raise RuntimeError('The unchanged Banach theorem must not acquire invented relationships')
    entry = {
        'id': 'banach', 'title': 'Mathlib · Banach fixed-point theorem',
        'description': 'The original mathlib Banach fixed-point theorem, unchanged. Its type parameter α and contraction f form the overview. Click α or Explore proof constructions to see the actual orbit map ℕ → α extracted from the proof. The inspector preserves the original proof, supporting lemmas, and local assumptions for extracted expressions. No adapter definitions or extra lens have been added.',
        'provenance': {'library': 'mathlib', 'version': 'v4.35.0', 'revision': revision,
            'theorem': original['name'],
            'source': 'https://github.com/leanprover-community/mathlib4/blob/' + revision + '/Mathlib/Topology/MetricSpace/Contracting.lean',
            'license': 'Apache-2.0', 'verified': True},
        'graph': graph,
    }
    data['demos'] = [d for d in data['demos'] if d['id'] != entry['id']] + [entry]

(root / 'web/demos.json').write_text(json.dumps(portable(data), ensure_ascii=False, indent=2) + '\n')
