# Cateye reference

[Getting started](../README.md)

## LaTeX labels

Import `Cateye` and annotate a declaration with `@[viz_label "..."]`. Supply TeX math without `$` delimiters; Lean string literals require doubled backslashes:

```lean
import Cateye

@[viz_label "\\mathcal{R}"]
inductive Request where
  | cached
  | fresh

attribute [viz_label "r_{\\mathrm{cached}}"] Request.cached

@[viz_label "\\rho"]
def respond : Request → Request := id
```

Labels work on exported objects, functions, constructors, and annotated theorem laws. The inspector retains the full Lean names and signatures. Missing or invalid labels fall back to the Lean name, with a notice for rendering errors.

The viewer bundles MathJax 3.2.2 with SVG output and no shared font cache. Math glyphs are SVG paths, so **Save SVG** preserves them without web fonts, external assets, or a TeX installation. The supported TeX packages are `base`, `ams`, and `newcommand`; automatic extension loading is disabled to keep rendering offline. This is math-label typesetting, not a full LaTeX document engine.

The demo includes object, morphism, and constructor labels. Enter `Request` to see the constructor transitions of `normalize`; enter `fresh`, then its `attempts` field, to explore the constructors of `Nat`. After changing code or labels, regenerate it:

```sh
lake exe cateye Demo Demo
```

Open `.cateye/index.html`, not the source template at `web/index.html`. With the current `--serve` server, regenerate the same output directory without `--serve` and refresh the browser. Older server versions that cached HTML at startup need one restart.

## Categorical relationship regions

The **Relationships** dropdown has independent checkboxes for product, coproduct, isomorphism, limit, colimit, lens, span, and cospan regions. Each kind has a distinct color. Products, coproducts, isomorphisms, and lenses are enabled by default. Limits, colimits, and detected spans/cospans can be enabled independently; overlapping descriptions of the same construction need not all be displayed at once. The choices persist while navigating or switching demos. Save SVG includes only the regions currently visible.

A **solid boundary** means the exporter found a typed property witness with no `sorry` dependency. A **dotted boundary** means the witness is incomplete (or directly declared as an axiom), or the region is only a detected arrow pattern. Selecting a region's label shows its objects, morphisms, and available Lean evidence. Detected spans/cospans are explicitly described as shapes, not as universal-property proofs. Hold a region label or focus it and press Space to collapse the participating objects into a summary node. You can also select the label and choose **Collapse to node**. Click the summary node to expand it. External arrows reconnect to the summary; internal arrows are hidden until expanded. This is a visual grouping, not a claim that the group is a new Lean type. Overlapping groups cannot be collapsed simultaneously; collapsing another restores the earlier one. Reset restores all groups.

The property adapters work in any project importing `Cateye`. They inspect the **type of the witness**, then export its actual object and map declarations. Neither extraction nor region rendering checks for demo names or uses stored demo coordinates. Only colors and display names are selected by relationship kind.

- `Cateye.IsProduct A B P fst snd` and `Cateye.IsCoproduct A B S inl inr` require existence and uniqueness for every test type.
- `Cateye.IsIsomorphism A B forward backward` requires both inverse laws. For example:

```lean
theorem isoWitness : Cateye.IsIsomorphism A B forward backward where
  left_inverse := backward_forward
  right_inverse := forward_backward
```

- `Cateye.FiniteDiagram n m` describes a finite diagram through `obj`, `source`, `target`, and `map`. `Cateye.IsLimit diagram apex legs` and `Cateye.IsColimit diagram apex legs` require commuting legs and the full universal factorization/uniqueness property. This supports non-discrete diagrams, not only products and coproducts. The exported region includes the apex, diagram objects, diagram maps, and cone/cocone legs. Empty diagrams work too.

The product demo has an additional limit witness for its discrete two-object diagram; the coproduct demo similarly has a colimit witness. The mathlib demo's isomorphism witness binds **forward/backward**, not the original injections. Colored arrow accents identify the maps participating in a region even when other arrows join the same objects.

Current scope is finite diagrams of Lean types and functions. Objects/apices must resolve to named types, and legs/maps must reduce to named unary functions exported in the selected graph. Indexing definitions are reduced by Lean; there is no source-text pattern matching. Export is bounded at 256 diagram objects and 512 diagram arrows. Unsupported witnesses produce diagnostics instead of a misleading region. Direct product/coproduct/isomorphism witnesses currently require closed named arguments.

This is explicit proof-backed registration, not automatic recognition of arbitrary theorem statements. It does not yet automatically adapt mathlib's general-category `IsLimit`/`IsColimit` structures or external lens libraries. A matching span/cospan shape alone never establishes a universal property. As elsewhere in the viewer, proof status tracks `sorry` rather than auditing all transitive axioms.

## What the graph means

Function arrows currently cover definitions with exactly one explicit argument and concrete named domain/codomain heads. The graph does not establish identity or composition laws.

Inside an inductive type, constructors become the diagram objects. Inside a constructor, its payload fields become objects; a field can be entered to inspect its named type. Structures open directly to their fields. Payload type metadata is exported separately from root objects, with traversal capped at 256 additional types. Empty or unavailable interiors display an explicit message. Breadcrumb navigation restores the parent expansion, filters, morphism expansion, selection, pan, and zoom. Internal arrows are equation branches of self-maps whose source and target constructors both belong to the selected type; external relationships are listed in the inspector. No arrows between fields are inferred.

Constructor expansion uses Lean equation theorems. A recognized constructor on an equation's input or output attaches that branch to its case. Unknown endpoints stay on the parent object.

`sorry` status uses Lean's transitive `collectAxioms` result, including imported proofs and opaque definitions. Available declaration bodies provide explanatory dependency paths; when imported bodies are unavailable, the path explicitly marks the missing detail. Teal means **no `sorryAx` dependency**, not an audit of all axioms or unsafe code. Every branch of an unfinished declaration inherits the declaration's yellow status; this version does not claim branch-level completeness.

Current scope: project/module or namespace selection, unary functions, and basic constructors. Fully generic endpoints, multiple explicit function arguments, dependent morphisms, nested pattern decomposition, and automatic composition are not modeled. Applied types are grouped by their named type constructor (e.g. `List Nat` and `List Bool` share the `List` object); signatures retain the full types. Objects use a convex layout: three form a right triangle, four form a square, and five or more form an evenly spaced regular polygon. Vertex ordering favors morphisms on the perimeter, then fewer crossings among diagonals. It finds the best order for up to eight objects and uses a bounded improvement search for larger graphs. Expanding a morphism does not give its equations extra weight in the ordering. Every arrow between distinct objects is a single straight segment, including diagonals and case arrows. Parallel/opposing arrows use offset endpoints. The polygon grows to keep lines clear of unrelated object boxes; labels seek space clear of objects, arrows, and other labels. Self-maps retain visible loops. Crossing diagonals are intentional.


## Lenses

`Cateye.IsLens S A get put` recognizes a lens over a source type `S` and focus type `A`. Supply named unary functions `get : S → A` and `put : S × A → S`, then prove:

```lean
theorem lensWitness : Cateye.IsLens S A get put where
  get_put := read_after_write
  put_get := write_back
  put_put := last_write_wins
```

The laws state `get (put (s, a)) = a`, `put (s, get s) = s`, and `put (put (s, a), b) = put (s, b)`. Cateye identifies the region from this witness, including its actual getter, setter, source, focus, and pair-input object. It does not infer lawful lenses from arbitrary getter/setter names. A witness using `sorry` has a dotted boundary.

The viewer currently groups applied product types under `Prod`, so different lenses can share the pair-input node. The inspector retains the exact setter signature. This also means their collapsed regions overlap; only one of those regions can be collapsed at a time.

See [nested lenses](../Demos/Lens.lean) and [inventory lenses](../Demos/InventoryLens.lean) for complete proofs.

## Constructions inside a proof

`lake exe cateye --theorem MODULE THEOREM` keeps the original theorem unchanged. Its overview shows type and function parameters. **Explore proof constructions** opens a second diagram; clicking a type parameter opens the constructions incident to that type. Breadcrumbs return to the overview, and SVG export uses the displayed view.

The extractor walks the elaborated proof term for local function definitions and lambda expressions with a single, nondependent input. Their domain and codomain types become objects. For example, mathlib's Banach proof contains `fun n => f^[n] x`, giving an actual `ℕ → α` arrow alongside `f : α → α`. No lens, wrapper function, or theorem-dependency arrow is invented.

The inspector labels these as **elaborated expressions**, displays their types, and lists captured values and proof assumptions. They are pretty-printed by Lean, not verbatim source fragments with exact source spans. The original theorem source remains available in the overview. Local functions that depend on `sorry`, including through a supplied local proof, are yellow. An unrelated gap elsewhere in the theorem does not automatically mark every extracted function yellow.

This initial pass does not unfold called definitions, recognize arbitrary compositions or universal properties, or turn points and proof terms into objects. Dependent function results are skipped with a diagnostic. Extraction is bounded at 15,000 visited expressions, 64 maps, and 256 dependencies per local context; interrupted/incomplete extraction is reported. These are constructions used **with** a type, not an assertion that they are internal components of an arbitrary space.

## Predicate and subtype recognition

The construction walker maintains Lean's local context as it enters lambdas and local bindings. It recognizes an actual `Subtype P` as explicit structure. From a local fact `h : P x`, where the final explicit argument has a non-propositional carrier and the remaining predicate has type `A → Prop`, it can also display the derived type `{x : A // P x}`. No declarations are added to the original proof.

Each subtype has its canonical inclusion into its carrier. This inclusion is labeled as derived. Membership is recorded as evidence about a value, not as a new type or an invented morphism. Inspecting the corresponding function expression or subtype shows that evidence and distinguishes assumptions, checked proofs in context, and `sorry`. Clicking a subtype drills down to its carrier/inclusion view.

The Banach demo now exposes self-maps and the subtype satisfying the contraction predicate, plus sequences and the subtype satisfying `CauchySeq`. The contraction hypothesis is an assumption; the orbit's Cauchy membership is backed by the proof's actual local evidence.

Predicates are keyed by their elaborated expressions and captured variables; simple eta expansion (`P` versus `fun x => P x`) is normalized. This first pass inspects theorem assumptions, local proof bindings, and explicit subtype constructors. It excludes implicit instance arguments and arbitrary logical/equality slices unless an explicit subtype supplies the intended predicate. It does not yet synthesize lifted maps from universal membership proofs, unpack every compound proposition, or infer limit operators. Subtype and membership extraction are bounded and report truncation.
