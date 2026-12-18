# Original mathlib proof, categorical visualization

This optional project pins mathlib to v4.36.0, matching Pudding's toolchain. Since Cateye moved into
Pudding it has not been rebuilt: run `lake update` here first. The bundled snapshots were exported with
mathlib v4.35.0. It
imports mathlib's original Schröder–Bernstein proof unchanged. `ProofDemos.lean`
is a new adapter: it supplies injections between two infinite sets and obtains
an equivalence from the original theorem. The graph still contains types and
functions, not theorem-dependency arrows. A large proof need not have many
categorical objects: this example has two main objects and four maps.

From this directory:

```sh
lake update
lake exe cache get Mathlib.SetTheory.Cardinal.SchroederBernstein
lake build ProofDemos
lake exe cateye ProofDemos ProofDemos.SchroederBernstein --serve
```

The exported graph and inspector will include the adapter's source and inverse
laws. `forward` and `backward` transitively depend on the original mathlib proof.
They are noncomputable functions obtained by classical choice.

Upstream proof:
https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean

Upstream authors: Johannes Hölzl and Mario Carneiro. Mathlib is Apache-2.0
licensed. This project imports that code rather than vendoring or rewriting it.

The example has been built and exported with mathlib v4.35.0 at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Its seven exported function arrows
(including field projections) and five laws have no `sorry` dependency. The
original `Function.Embedding.schroeder_bernstein_of_rel` source is included as
supporting evidence for the existence law.

The `isomorphismWitness` certifies `forward` and `backward` using both inverse laws. It produces a solid Isomorphism region and accents those two maps; `embed` and `encode` are not asserted to be inverses.

The verified snapshot is bundled as **Mathlib · Schröder–Bernstein** in the
normal View selector and in `--demos`. Browsing it works offline without installing
mathlib. From the cateye root, regenerate it with:

```sh
python3 scripts/update_demos.py --mathlib
```

The snapshot stores its mathlib version, exact commit, and source URL. Core-only
demo regeneration preserves the last verified mathlib snapshot.

## Banach fixed-point theorem — unchanged source

The **Mathlib · Banach fixed-point theorem** snapshot imports the original theorem directly. It contains no custom adapter definitions or added lenses. The diagram shows its type parameter `α` and self-map `f`; the theorem's full signature, original proof, and directly referenced theorem sources are in the inspector.

```sh
lake exe cache get Mathlib.Topology.MetricSpace.Contracting
lake exe cateye --theorem Mathlib.Topology.MetricSpace.Contracting ContractingWith.exists_fixedPoint --output .cateye/banach --serve
```

This is the extended-metric-space version: assuming completeness, a contraction, and finite distance from the initial point to its image, it proves existence, convergence of iterates, and a geometric error bound. Its published mathlib source and revision are recorded in the demo. The graph remains categorical, not a dependency graph of proof steps.

Use **Explore proof constructions** or click `α` to inspect the actual orbit expression `fun n => f^[n] x` as a map from `ℕ` to `α`. Its local context (`α`, `f`, `x`) is retained. This is extracted from the original elaborated proof, not added to the mathlib source.
