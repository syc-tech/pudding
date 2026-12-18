import io
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest
import urllib.request
import urllib.error
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
# Cateye is built by the Lake package one folder up.
REPO = ROOT.parent


def run(*args, cwd=ROOT):
    return subprocess.run(args, cwd=cwd, check=True, text=True, capture_output=True).stdout


class Integration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        run('lake', 'exe', 'cateye', 'Demos.Requests', 'Demo', '--output', str(ROOT / '.cateye'), cwd=REPO)
        cls.graph = json.loads((ROOT / '.cateye/graph.json').read_text())
        cls.edges = {e['id']: e for e in cls.graph['edges']}
        run('lake', 'exe', 'cateye', '--demos', '--output', str(ROOT / '.cateye/demos'), cwd=REPO)

    def test_sorry_and_equations(self):
        self.assertEqual(len(self.graph['nodes']), 3)
        self.assertEqual(len(self.graph['edges']), 4)
        self.assertEqual(self.edges['Demo.respond']['status'], 'checked')
        partial = self.edges['Demo.validateRequest']
        self.assertEqual(partial['status'], 'sorry')
        self.assertIn(['Demo.validateRequest', 'Demo.pendingResponse', 'sorryAx'], partial['sorryPaths'])
        eqs = self.edges['Demo.respond']['methods'][0]['equations']
        self.assertEqual(len(eqs), 3)
        self.assertEqual(eqs[2]['sourceCase'], 'Demo.Request.invalid')
        self.assertEqual(eqs[2]['targetCase'], 'Demo.Response.failure')

    def test_standalone_javascript_syntax(self):
        html = (ROOT / '.cateye/index.html').read_text()
        self.assertNotIn('__CATEYE_DATA__', html)
        script = re.search(r'<script id="viewer-script">\n(.*?)</script>', html, re.S)[1]
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'viewer.js'
            path.write_text(script)
            run('node', '--check', str(path))

    def test_latex_labels_and_viewer_runtime(self):
        node = next(n for n in self.graph['nodes'] if n['id'] == 'Demo.Request')
        self.assertEqual(node['declaration']['latex'], r'\mathcal{R}')
        self.assertEqual(node['cases'][1]['fields'][0]['typeName'], 'Nat')
        self.assertIn('Nat', [n['id'] for n in self.graph['internalTypes']])
        self.assertEqual(node['cases'][0]['latex'], r'r_{\mathrm{cached}}')
        self.assertEqual(self.edges['Demo.respond']['latex'], r'\rho')
        self.assertTrue(all(e['kind'] == 'function' for e in self.graph['edges']))
        self.assertIn('def respond', self.edges['Demo.respond']['evidence']['source']['code'])
        run('node', 'tests/viewer.test.mjs')
        run('node', 'tests/layout.test.mjs')

    def test_set_demos_and_universal_properties(self):
        suite = json.loads((ROOT / '.cateye/demos/graph.json').read_text())
        graphs = {demo['id']: demo['graph'] for demo in suite['demos']}
        banach = graphs['banach']
        self.assertEqual(banach['graphMode'], 'theoremContext')
        self.assertEqual(len(banach['nodes']), 1)
        self.assertEqual([e['name'] for e in banach['edges']], ['f'])
        self.assertEqual(banach['relationships'], [])
        self.assertEqual(banach['laws'][0]['declaration']['name'], 'ContractingWith.exists_fixedPoint')
        self.assertIn('cauchySeq_tendsto_of_complete', banach['laws'][0]['declaration']['source']['code'])
        self.assertTrue(banach['laws'][0]['supporting'])
        constructions = banach['proofConstructions']
        orbit = next(e for e in constructions['edges'] if e.get('origin') == 'proofExpression')
        self.assertIn('f^[n] x', orbit['evidence']['expression'])
        self.assertEqual(orbit['status'], 'checked')
        self.assertTrue({'f', 'x'} <= {v['name'] for v in orbit['evidence']['localContext']})
        self.assertFalse(any('stopped' in d.lower() for d in constructions['diagnostics']))
        cauchy = next(n for n in constructions['nodes'] if n.get('predicate') == 'CauchySeq')
        membership = next(m for m in constructions['memberships'] if m['subtype'] == cauchy['id'])
        self.assertEqual(cauchy['subtypeOrigin'], 'predicate')
        self.assertEqual(membership['status'], 'checked')
        self.assertEqual(membership['construction'], orbit['id'])
        self.assertFalse(any(n.get('predicate', '').startswith('@CompleteSpace') for n in constructions['nodes']))


        for demo, expected in [('lens', 3), ('inventory-lens', 1)]:
            lenses = [r for r in graphs[demo]['relationships'] if r['kind'] == 'lens']
            self.assertEqual(len(lenses), expected)
            self.assertTrue(all(r['status'] == 'proved' for r in lenses))
            self.assertTrue(all(len(r['nodes']) == 3 and len(r['edges']) == 2 for r in lenses))
            self.assertFalse(graphs[demo]['diagnostics'])

        self.assertEqual(set(graphs), {'requests', 'product', 'coproduct', 'exponential', 'euclid', 'schroeder-bernstein', 'lens', 'inventory-lens', 'banach', 'riemann-hypothesis'})
        for name in ['product', 'coproduct', 'exponential']:
            graph = graphs[name]
            self.assertTrue(graph['edges'])
            self.assertTrue(all(e['status'] == 'checked' for e in graph['edges']))
            self.assertTrue(all(law['status'] == 'checked' for law in graph['laws']))
        self.assertEqual([len(graphs[n]['laws']) for n in ['product','coproduct','exponential']], [6,6,9])
        for kind in ['product', 'coproduct']:
            groups = [r for r in graphs[kind]['relationships'] if r['kind'] == kind]
            self.assertEqual(len(groups), 1)
            self.assertEqual(groups[0]['kind'], kind)
            self.assertEqual(groups[0]['status'], 'proved')
            self.assertEqual(len(groups[0]['nodes']), 3)
            self.assertEqual(len(groups[0]['edges']), 2)
        for demo, kind in [('product', 'limit'), ('coproduct', 'colimit')]:
            group = next(r for r in graphs[demo]['relationships'] if r['kind'] == kind)
            self.assertEqual(group['status'], 'proved')
            self.assertEqual(len(group['nodes']), 3)
            self.assertEqual(len(group['edges']), 2)
            self.assertEqual(graphs[demo]['diagnostics'], [])
        euclid = graphs['euclid']
        self.assertEqual(len(euclid['laws']), 3)
        self.assertTrue(all(law['status'] == 'checked' for law in euclid['laws']))
        scale = next(law for law in euclid['laws'] if law['declaration']['name'].endswith('scale_preserves_gcd'))
        supporting = next(d for d in scale['supporting'] if d['name'] == 'Nat.gcd_mul_left')
        self.assertIn('induction n, k using gcd.induction', supporting['source']['code'])
        sb = graphs['schroeder-bernstein']
        self.assertEqual(len(sb['laws']), 5)
        self.assertEqual(len(sb['edges']), 7)
        self.assertTrue(all(d['status'] == 'checked' for d in sb['laws'] + sb['edges']))
        iso = next(r for r in sb['relationships'] if r['kind'] == 'isomorphism')
        self.assertEqual(iso['status'], 'proved')
        self.assertEqual(set(iso['nodes']), {'ProofDemos.SchroederBernstein.A', 'ProofDemos.SchroederBernstein.B'})
        self.assertEqual(set(iso['edges']), {'ProofDemos.SchroederBernstein.forward', 'ProofDemos.SchroederBernstein.backward'})
        original = next(d for law in sb['laws'] for d in law['supporting']
                        if d['name'] == 'Function.Embedding.schroeder_bernstein_of_rel')
        self.assertIn('F.lfp', original['source']['code'])
        snapshot = next(d for d in suite['demos'] if d['id'] == 'schroeder-bernstein')
        self.assertEqual(snapshot['provenance']['version'], 'v4.35.0')
        self.assertEqual(snapshot['provenance']['revision'], '56a005855ea17e0b0958f73ec801ae140b0a1679')
        product = graphs['product']
        pair = next(e for e in product['edges'] if e['id'].endswith('.pair'))
        self.assertEqual((pair['source'], pair['target']), ('Demos.Product.X','Demos.Product.Product'))
        coproduct = graphs['coproduct']
        inl = next(e for e in coproduct['edges'] if e['id'].endswith('.inl'))
        self.assertEqual((inl['source'], inl['target']), ('Demos.Coproduct.A','Demos.Coproduct.Coproduct'))
        exp = graphs['exponential']
        evaluation = next(e for e in exp['edges'] if e['id'].endswith('.evaluate'))
        self.assertEqual((evaluation['source'],evaluation['target']), ('Demos.Exponential.EvaluationInput','Demos.Exponential.B'))
        names = {law['declaration']['name'] for law in exp['laws']}
        self.assertIn('Demos.Exponential.to_of', names)
        self.assertIn('Demos.Exponential.curry_set_unique', names)
        generic = next(law for law in exp['laws'] if law['declaration']['name'].endswith('.curry_set_unique'))
        self.assertIn('T : Type', generic['declaration']['signature'])

    def test_intrinsic_type_structure(self):
        run('lake', '-d', str(REPO), 'env', 'lean', 'tests/fixtures/TypeStructure.lean')
        graph = json.loads((ROOT / '.cateye/type-structure-test.json').read_text())
        nodes = {n['id']: n for n in graph['nodes'] + graph['internalTypes']}
        dispatch = nodes['TypeStructure.Dispatch']
        self.assertEqual(dispatch['kind'], 'structure')
        self.assertEqual([f['name'] for f in dispatch['cases'][0]['fields']], ['sku', 'available'])
        self.assertTrue(all(not f['dependent'] for f in dispatch['cases'][0]['fields']))
        dependent = nodes['TypeStructure.DependentRecord']['cases'][0]['fields']
        self.assertEqual([f['dependent'] for f in dependent], [False, True])
        nat = nodes['Nat']
        self.assertEqual([c['name'] for c in nat['cases']], ['Nat.zero', 'Nat.succ'])
        self.assertEqual(nat['cases'][0]['fields'], [])
        self.assertEqual(nat['cases'][1]['fields'][0]['typeName'], 'Nat')

    def test_general_relationship_witnesses(self):
        run('lake', '-d', str(REPO), 'env', 'lean', 'tests/fixtures/Relationships.lean')
        graph = json.loads((ROOT / '.cateye/relationships-test.json').read_text())
        context = json.loads((ROOT / '.cateye/theorem-context-test.json').read_text())
        self.assertEqual(context['graphMode'], 'theoremContext')
        self.assertEqual(len(context['nodes']), 2)
        self.assertEqual(len(context['edges']), 1)
        self.assertEqual(context['edges'][0]['name'], 'f')
        self.assertEqual(context['relationships'], [])
        self.assertIn('True.intro', context['laws'][0]['declaration']['source']['code'])
        self.assertEqual(graph['diagnostics'], [])
        groups = {r['id'].split('.')[-1]: r for r in graph['relationships']}
        self.assertEqual(groups['reversible']['status'], 'proved')
        self.assertEqual(groups['assumedIso']['status'], 'unproven')
        self.assertEqual(groups['lawfulFocus']['kind'], 'lens')
        self.assertEqual(groups['lawfulFocus']['status'], 'proved')
        self.assertEqual(groups['incompleteFocus']['status'], 'unproven')
        self.assertEqual(set(groups['lawfulFocus']['edges']), {'UnrelatedNames.observe', 'UnrelatedNames.overwrite'})
        self.assertEqual(groups['unfinishedIso']['status'], 'unproven')
        self.assertIn(['UnrelatedNames.unfinishedIso', 'UnrelatedNames.unfinishedLeft', 'sorryAx'], groups['unfinishedIso']['sorryPaths'])
        self.assertEqual(groups['sourceLimit']['kind'], 'limit')
        self.assertEqual(groups['sourceLimit']['status'], 'proved')
        self.assertEqual(set(groups['sourceLimit']['edges']), {'UnrelatedNames.keepStart', 'UnrelatedNames.send'})
        self.assertEqual(groups['targetColimit']['kind'], 'colimit')
        self.assertEqual(groups['targetColimit']['status'], 'proved')
        self.assertEqual(set(groups['targetColimit']['edges']), {'UnrelatedNames.send', 'UnrelatedNames.keepFinish'})
        for name in ['unfinishedLimit', 'unfinishedColimit']:
            self.assertEqual(groups[name]['status'], 'unproven')
            self.assertTrue(groups[name]['sorryPaths'])
        self.assertEqual(groups['terminal']['nodes'], ['Unit'])
        self.assertEqual(groups['initial']['nodes'], ['Empty'])
        self.assertEqual(groups['terminal']['edges'], [])
        self.assertEqual(groups['initial']['edges'], [])
        self.assertTrue(all(r['status'] == 'proved' for r in [groups['terminal'], groups['initial']]))

    def test_installed_mathlib_example(self):
        project = ROOT / 'examples/mathlib'
        if not (project / '.lake/packages/mathlib/Mathlib').is_dir():
            self.skipTest('Optional mathlib installation is not present; bundled snapshot is still tested')
        run('lake', 'exe', 'cateye', 'ProofDemos', 'ProofDemos.SchroederBernstein', cwd=project)
        actual = json.loads((project / '.cateye/graph.json').read_text())
        bundle = json.loads((ROOT / 'web/demos.json').read_text())
        saved = next(d['graph'] for d in bundle['demos'] if d['id'] == 'schroeder-bernstein')
        self.assertEqual([e['id'] for e in actual['edges']], [e['id'] for e in saved['edges']])
        self.assertTrue(all(d['status'] == 'checked' for d in actual['laws'] + actual['edges']))
        self.assertTrue(all(e['kind'] == 'function' for e in actual['edges']))

    def test_predicate_subtypes(self):
        run('lake', '-d', str(REPO), 'env', 'lean', 'tests/fixtures/Predicates.lean')
        def read(case):
            return json.loads((ROOT / f'.cateye/predicate-{case}.json').read_text())['proofConstructions']
        derived = read('derived')
        self.assertEqual(len([n for n in derived['nodes'] if n.get('subtypeOrigin') == 'predicate']), 2)
        self.assertEqual({m['status'] for m in derived['memberships']}, {'assumed'})
        explicit = read('explicit')
        subtypes = [n for n in explicit['nodes'] if n.get('subtypeOrigin')]
        self.assertEqual(len(subtypes), 1, 'Eta-expanded predicates share one subtype')
        self.assertEqual(subtypes[0]['subtypeOrigin'], 'explicit')
        pending = read('unfinished')
        self.assertEqual(pending['memberships'][0]['status'], 'sorry')
        self.assertTrue(all(e['status'] == 'checked' for e in pending['edges']), 'Canonical inclusions do not depend on membership proofs')
        self.assertEqual({m['status'] for m in read('multiple')['memberships']}, {'assumed', 'checked'})
        gap = read('gap')
        self.assertEqual(gap['memberships'][0]['status'], 'sorry')
        self.assertTrue(all(e['status'] == 'sorry' for e in gap['edges']))
        function = read('function')
        self.assertTrue(function['memberships'][0]['construction'])
        singleton = read('singleton')
        self.assertEqual(singleton['memberships'][0]['status'], 'checked')
        self.assertEqual(singleton['memberships'][0]['value'], 'x')
        for case in ['derived', 'explicit', 'unfinished', 'function', 'singleton', 'gap']:
            graph = read(case)
            self.assertFalse(any('stopped' in d.lower() for d in graph['diagnostics']))
            for edge in graph['edges']:
                if edge.get('origin') == 'subtypeInclusion':
                    node = next(n for n in graph['nodes'] if n['id'] == edge['source'])
                    self.assertEqual(edge['target'], node['carrier'])
                    self.assertTrue(edge['evidence']['derived'])

    def test_proof_constructions(self):
        run('lake', '-d', str(REPO), 'env', 'lean', 'tests/fixtures/Constructions.lean')
        def read(case):
            return json.loads((ROOT / f'.cateye/construction-{case}.json').read_text())
        def extracted(graph):
            return [e for e in graph['proofConstructions']['edges'] if e.get('origin') == 'proofExpression']
        composition = read('composition')
        maps = extracted(composition)
        self.assertEqual(len(maps), 1, 'A named lambda is not duplicated as an anonymous expression')
        self.assertEqual(maps[0]['name'], 'composed')
        self.assertIn('g (f a)', maps[0]['evidence']['expression'])
        self.assertTrue({'A', 'B', 'f', 'g'} <= {v['name'] for v in maps[0]['evidence']['localContext']})
        self.assertEqual(maps[0]['source'], maps[0]['target'])
        contexts = extracted(read('contexts'))
        self.assertEqual(len(contexts), 2, 'Functions with different captured values remain distinct')
        self.assertNotEqual(contexts[0]['evidence']['localContext'], contexts[1]['evidence']['localContext'])
        self.assertEqual(extracted(read('partial'))[0]['status'], 'sorry')
        independent = read('independent')
        self.assertEqual(independent['laws'][0]['status'], 'sorry')
        self.assertEqual(extracted(independent)[0]['status'], 'checked', 'An unrelated proof gap does not taint a complete function')
        captured = extracted(read('captured'))[0]
        self.assertEqual(captured['status'], 'sorry', 'A supplied sorry proof is not mistaken for an assumption')
        self.assertTrue(any(v['name'] == 'equality' and v['proof'] and v['value'] for v in captured['evidence']['localContext']))
        dependent = read('dependent')['proofConstructions']
        self.assertEqual(dependent['extractedCount'], 0)
        self.assertTrue(any('dependent function' in d for d in dependent['diagnostics']))
        for case in ['composition', 'contexts', 'partial', 'independent', 'captured', 'dependent']:
            graph = read(case)['proofConstructions']
            ids = {n['id'] for n in graph['nodes']}
            self.assertTrue(all(e['source'] in ids and e['target'] in ids for e in graph['edges']))
            self.assertFalse(any('stopped' in d.lower() for d in graph['diagnostics']))

    def test_generated_lens_scaffolds(self):
        for variant in [[], ['--reuse'], ['--placeholders']]:
            args = ['node', 'tests/scaffold.test.mjs', '--emit'] + variant
            source = run(*args)
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / 'GeneratedLens.lean'
                path.write_text(source)
                output = run('lake', '-d', str(REPO), 'env', 'lean', str(path))
                self.assertIn('declaration uses `sorry`', output)

    def test_consumer_package(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            # The consumer uses this checkout and the packages it has already fetched.
            packages = json.dumps(str(REPO / '.lake/packages'))
            (root / 'lean-toolchain').write_text((REPO / 'lean-toolchain').read_text())
            (root / 'lakefile.toml').write_text(
                f'name = "consumer"\npackagesDir = {packages}\n[[require]]\nname = "pudding"\n'
                f'path = {json.dumps(str(REPO))}\n[[lean_lib]]\nname = "Consumer"\n')
            (root / 'Consumer.lean').write_text('''import Cateye
namespace Consumer
inductive Input where | a | b
inductive Output where | yes | no
def complete : Input → Output | .a => .yes | .b => .no
def incomplete : Input → Output := sorry
def indirect (x : Input) : Output := incomplete x
def identity (x : Input) : Input := x
def reverse : Output → Input | .yes => .a | .no => .b
theorem localIso : Cateye.IsIsomorphism Input Output complete reverse where
  left_inverse x := by cases x <;> rfl
  right_inverse x := by cases x <;> rfl
theorem pendingProduct : Cateye.IsProduct Input Output Input identity complete := sorry
axiom assumedProduct : Cateye.IsProduct Input Output Input identity complete
end Consumer
''')
            run('lake', 'exe', 'cateye', 'Consumer', 'Consumer', '--output', 'output with spaces', cwd=root)
            graph = json.loads((root / 'output with spaces/graph.json').read_text())
            edges = {e['id']: e for e in graph['edges']}
            self.assertEqual(edges['Consumer.indirect']['status'], 'sorry')
            self.assertEqual(edges['Consumer.complete']['status'], 'checked')
            groups = {r['id']: r for r in graph['relationships']}
            self.assertEqual(groups['Consumer.localIso']['status'], 'proved')
            self.assertEqual(groups['Consumer.localIso']['kind'], 'isomorphism')
            self.assertEqual(groups['Consumer.pendingProduct']['status'], 'unproven')
            self.assertTrue(groups['Consumer.pendingProduct']['sorryPaths'])
            self.assertEqual(groups['Consumer.assumedProduct']['status'], 'unproven')
            self.assertTrue((root / 'output with spaces/index.html').exists())
            (root / 'Consumer').mkdir()
            (root / 'Consumer/Extra.lean').write_text('namespace Unrelated\ninductive A where | a\ninductive B where | b\ndef map : A → B := fun _ => .b\nend Unrelated\n')
            run('lake', 'exe', 'cateye', '--output', 'project-view', cwd=root)
            project = json.loads((root / 'project-view/graph.json').read_text())
            self.assertIn('Unrelated.map', [e['id'] for e in project['edges']])
            self.assertIn('Consumer.complete', [e['id'] for e in project['edges']])
            self.assertFalse(any(e['id'].startswith('Demo.') for e in project['edges']))
            template = ROOT / 'web/index.html'
            original = template.read_text()
            try:
                template.write_text(original + '\n<!-- asset-rebuild-regression -->\n')
                run('lake', 'exe', 'cateye', 'Consumer', 'Consumer', '--output', 'output with spaces', cwd=root)
                self.assertIn('asset-rebuild-regression', (root / 'output with spaces/index.html').read_text())
            finally:
                template.write_text(original)
            result = subprocess.run(['lake', 'exe', 'cateye', 'DoesNotExist', 'Consumer'], cwd=root, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            (root / 'lakefile.toml').unlink()
            (root / 'lakefile.lean').write_text(
                f'import Lake\nopen Lake DSL\npackage consumer where\n  srcDir := "src"\n  packagesDir := {packages}\n'
                f'require pudding from {json.dumps(str(REPO))}\n'
                'lean_lib Consumer\n')
            (root / 'src').mkdir()
            shutil.move(root / 'Consumer.lean', root / 'src/Consumer.lean')
            shutil.move(root / 'Consumer', root / 'src/Consumer')
            run('lake', 'exe', 'cateye', '--output', 'lean-config-view', cwd=root)
            project = json.loads((root / 'lean-config-view/graph.json').read_text())
            self.assertIn('Unrelated.map', [e['id'] for e in project['edges']])
            complete = next(e for e in project['edges'] if e['id'] == 'Consumer.complete')
            self.assertIn('def complete', complete['evidence']['source']['code'])

    def test_save_handler_without_network(self):
        spec = importlib.util.spec_from_file_location('viewer_server', ROOT / 'web/server.py')
        server = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(server)
        class Connection:
            def __init__(self, raw):
                self.reader = io.BytesIO(raw)
                self.response = bytearray()
            def makefile(self, *args):
                return self.reader
            def sendall(self, content):
                self.response.extend(content)
        with tempfile.TemporaryDirectory() as folder:
            handler = server.make_handler('viewer', Path(folder), 'test-token')
            handler.log_message = lambda *args: None
            svg = b'<svg xmlns="http://www.w3.org/2000/svg" viewBox="1 2 300 200"><text>expanded cases</text></svg>'
            def request(body, token, endpoint='/export-svg'):
                raw = (f'POST {endpoint} HTTP/1.0\r\nContent-Length: {len(body)}\r\nX-Cateye-Token: {token}\r\n\r\n').encode() + body
                conn = Connection(raw)
                handler(conn, ('127.0.0.1', 1), object())
                return bytes(conn.response)
            response = request(svg, 'test-token')
            self.assertIn(b'200 OK', response)
            saved = Path(json.loads(response.split(b'\r\n\r\n', 1)[1])['file'])
            self.assertEqual(saved.read_bytes(), svg)
            self.assertEqual(saved.parent, Path(folder))
            self.assertIn(b'403 Forbidden', request(svg, 'wrong'))
            self.assertIn(b'400 Bad Request', request(b'invalid', 'test-token'))
            self.assertIn(b'403 Forbidden', request(b'def x := 1', 'wrong', '/export-lean'))
            self.assertIn(b'400 Bad Request', request(b'\xff', 'test-token', '/export-lean'))
            from unittest.mock import patch
            with patch.object(server.subprocess, 'run', return_value=subprocess.CompletedProcess([], 0, 'warning: sorry', '')) as check:
                response = request(b'def x : Nat := by sorry', 'test-token', '/export-lean')
                saved_lean = json.loads(response.split(b'\r\n\r\n', 1)[1])
                self.assertTrue(saved_lean['verified'])
                self.assertEqual(Path(saved_lean['file']).read_text(), 'def x : Nat := by sorry')
                self.assertEqual(check.call_args.args[0][:3], ['lake', 'env', 'lean'])
            with patch.object(server.subprocess, 'run', return_value=subprocess.CompletedProcess([], 1, '', 'type mismatch')):
                response = request(b'def bad : Nat := true', 'test-token', '/export-lean')
                result = json.loads(response.split(b'\r\n\r\n', 1)[1])
                self.assertFalse(result['verified'])
                self.assertIn('type mismatch', result['diagnostics'])

            # Exercise the real Lean subprocess through the endpoint, without sockets.
            handler = server.make_handler('viewer', REPO, 'test-token')
            source = run('node', 'tests/scaffold.test.mjs', '--emit').encode()
            response = request(source, 'test-token', '/export-lean')
            result = json.loads(response.split(b'\r\n\r\n', 1)[1])
            try:
                self.assertTrue(result['verified'], result.get('diagnostics'))
                self.assertIn('sorry', result['diagnostics'])
            finally:
                Path(result['file']).unlink()
            html_path = Path(folder) / 'index.html'
            html_path.write_text('before __CATEYE_SAVE_TOKEN__')
            live = server.make_handler(html_path, Path(folder), 'test-token')
            live.log_message = lambda *args: None
            def get_page():
                conn = Connection(b'GET / HTTP/1.0\r\n\r\n')
                live(conn, ('127.0.0.1',1), object())
                return bytes(conn.response)
            self.assertIn(b'before test-token', get_page())
            html_path.write_text('after __CATEYE_SAVE_TOKEN__')
            self.assertIn(b'after test-token', get_page())

    def test_server_saves_svg_in_launch_directory(self):
        with tempfile.TemporaryDirectory() as folder:
            process = subprocess.Popen(
                ['python3', '-u', str(ROOT / 'web/server.py'), str(ROOT / '.cateye/index.html'), '--port', '0'],
                cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            try:
                line = process.stdout.readline().strip()
                if not line:
                    error = process.stderr.read()
                    if 'PermissionError' in error:
                        self.skipTest('Environment disallows binding a localhost socket')
                    self.fail(error)
                url = line.split(' ', 1)[1]
                with urllib.request.urlopen(url) as response:
                    page = response.read().decode()
                token = re.search(r"const saveToken='([^']+)'", page)[1]
                svg = b'<svg xmlns="http://www.w3.org/2000/svg" viewBox="10 20 300 200"><text x="20" y="40">current view</text></svg>'
                req = urllib.request.Request(url+'/export-svg', data=svg, headers={'X-Cateye-Token': token, 'Content-Type': 'image/svg+xml'})
                with urllib.request.urlopen(req) as response:
                    saved = Path(json.loads(response.read())['file'])
                self.assertEqual(saved.parent.resolve(), Path(folder).resolve())
                self.assertEqual(saved.read_bytes(), svg)
                self.assertEqual(ET.parse(saved).getroot().get('viewBox'), '10 20 300 200')
                with urllib.request.urlopen(req) as response:
                    second = Path(json.loads(response.read())['file'])
                self.assertNotEqual(saved, second)
                with self.assertRaises(urllib.error.HTTPError) as blocked:
                    urllib.request.urlopen(urllib.request.Request(url+'/export-svg', data=svg))
                self.assertEqual(blocked.exception.code, 403)
                with self.assertRaises(urllib.error.HTTPError) as invalid:
                    urllib.request.urlopen(urllib.request.Request(url+'/export-svg', data=b'not SVG', headers={'X-Cateye-Token':token}))
                self.assertEqual(invalid.exception.code, 400)
            finally:
                process.terminate()
                process.communicate(timeout=10)


if __name__ == '__main__':
    unittest.main()
