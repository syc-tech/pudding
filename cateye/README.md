# Cateye

Explore your Lean project as an interactive diagram: types are objects, functions are arrows, and arrows that depend on `sorry` are highlighted in yellow. Inspect Lean source, navigate inside types, and export the current view as SVG.

Cateye runs locally. It needs no npm installation or hosted service.

Cateye is part of [Pudding](../README.md) and builds from the same Lake package, on Pudding's Lean
toolchain.

## Run it

From a Pudding checkout, this draws Pudding's own libraries:

```sh
lake exe cateye
```

Open **`.cateye/index.html`** in your browser. `lake exe cateye --demos` draws the bundled examples.

In a Pudding site, signed-in editors can open the viewer at **`/cateye`** (the **Diagrams** link). It shows
the graph that `lake exe cateye` last wrote to `.cateye/graph.json` in the site's folder, and the bundled
examples when there is none. Run the command again after changing Lean code, then reload the page.

## Add Cateye to your project

Add Pudding to your project's **existing** Lake configuration. Your project must use Pudding's Lean
toolchain.

**`lakefile.toml`:**

```toml
[[require]]
name = "pudding"
git = "https://github.com/syc-tech/pudding.git"
rev = "main"
```

**`lakefile.lean`:**

```lean
require pudding from git
  "https://github.com/syc-tech/pudding.git" @ "main"
```

To use a local checkout, including changes not yet pushed, use a path dependency instead
(`path = "/absolute/path/to/pudding"`, or `require pudding from "/absolute/path/to/pudding"`).

Then run from **your project's root**:

```sh
lake update
lake exe cateye
```

Open **`.cateye/index.html`** in your browser. Cateye builds and discovers the current package's modules automatically. You do not need to import `Cateye` or annotate declarations for the basic graph. Dependencies are not scanned as project modules. A package with several programs is drawn from its libraries only, because each program's root module defines `main`.

Add `.cateye/` to your project's `.gitignore` to keep generated views out of version control.

## Explore your code

| Action | How |
| --- | --- |
| Inspect an arrow's Lean source | Click the arrow. |
| Enter an object's internals and inspect its source | Click the object. |
| Expand or collapse an object in context | Hold it, or focus it and press Space. |
| Expand or collapse a morphism's equations | Hold the arrow, or focus it and press Space. |
| Return to a parent view | Click an ancestor breadcrumb, or press Escape. |
| Follow a morphism to another object | Use the incoming/outgoing links in the inspector. |
| Move around the diagram | Drag to pan; scroll to zoom. |
| Filter arrows | Type in **Filter morphisms…**. It matches Lean function and endpoint type names; objects remain visible. |
| Collapse a categorical region | Hold its label or press Space; click the resulting node to expand. |
| Show categorical regions | Choose kinds in **Relationships**. |
| Export what you see | Click **Save SVG**. Filters, expansion, pan, and zoom are preserved. |

Views initially show three levels of object structure. Use **View** to switch between your project and the bundled demos.

For a smaller graph, specify an importable module and a namespace:

```sh
lake exe cateye MyProject.MyModule MyProject
```

Replace those names with your own. After changing Lean code, rerun the same command and refresh the browser. There is no automatic rebuild yet.

## Save SVGs into your project

By default, **Save SVG** downloads through your browser. To save directly into the directory where you launch Cateye, run:

```sh
lake exe cateye --serve
```

This requires **Python 3**. Open **http://127.0.0.1:8765**. SVGs are saved as `cateye-<timestamp>.svg` in the launch directory. Stop the server with Ctrl-C.

While the server is running, regenerate the view in another terminal with `lake exe cateye`, then refresh. You can also combine module/namespace selection with `--serve`. Use `--output DIRECTORY` to change where HTML and JSON are generated.

## Labels and categorical relationships

For optional math labels, import `Cateye` and annotate declarations:

```lean
import Cateye

@[viz_label "\\mathcal{R}"]
inductive Request where
  | cached
  | fresh
```

Categorical regions come from typed witnesses such as `Cateye.IsProduct`, `Cateye.IsIsomorphism`, and `Cateye.IsLimit`, and `Cateye.IsLens`. They work with your own declarations; they are not tied to the demos. Solid boundaries indicate witnesses without `sorry`; dotted boundaries indicate incomplete/assumed witnesses or detected arrow patterns.

See the [reference](docs/reference.md) for labels, witness definitions, and export details, or the [demo guide](docs/demos.md) for examples.

## Edit relationships and scaffold a lens

Relationship names in **Relationships** are draggable; their checkboxes toggle existing regions. Dropping a name onto a type opens its role slots. **Undo** / **Redo** (⌘/Ctrl Z and ⌘/Ctrl Shift Z) restore draft edits, including closing a draft. They do not modify or delete saved files. History resets when switching views.

Code generation currently supports lenses; other relationship types support assigning roles, with diagram objects/arrows for limits and colimits.

Under **Relationships**, drag **Lens** onto a type (or click it). Assign source and focus types in the slots; drag objects into them or use the dropdowns. Compatible existing getters/setters can be reused. Red maps and laws are missing.

Expanded coproduct drafts show outgoing morphisms composed with each injection; product drafts show incoming morphisms composed with each projection. Missing structural maps make these branches red. Select a branch to inspect both maps; **Collapse scaffold** hides the draft branches and restores the original view. These compositions do not certify a universal property or create new Lean declarations.

Each type slot has a **New type** action, and each morphism slot has **New function**. Enter a name to create and assign a draft placeholder; assign the endpoint types first for functions. Placeholders appear red in the diagram and can be reused in compatible slots or undone. Lens generation includes the selected placeholder types and functions as `sorry` definitions. Other relationship kinds currently keep these edits in the draft only.

With `--serve`, click **Generate** beside a missing part. Cateye saves a new `.lean` file in the launch directory and runs Lean on it. A successful check turns the scaffold yellow: it type-checks but still contains `sorry`. Errors stay visible and the missing parts remain red. Existing modules are not edited.

Add the generated file to your library's source directory and import it, replace the `sorry` placeholders, then regenerate Cateye. In standalone HTML mode, generation only downloads the file; use `--serve` for verification. Scaffold assignments last for the current view/session.

To inspect an existing theorem unchanged, including its original proof and the type/function parameters in its statement:

```sh
lake exe cateye --theorem MyProject.MyModule MyProject.myTheorem
```

The **Mathlib · Banach fixed-point theorem** demo uses this mode directly, without wrapper definitions or added relationships. Click **Explore proof constructions** (or a type parameter) to see local functions and lambda expressions extracted from the proof, with their types and local assumptions. Banach exposes its orbit map `ℕ → α`, the sequence/Cauchy-sequence types, and the actual membership proof. Derived subtype views and canonical inclusions are labeled separately from source expressions.

## Current limitations

- Arrows currently cover functions with one explicit argument and supported named endpoint types. Generic, dependent, and multiargument functions may be omitted.
- Applied types are grouped by their named type constructor: for example, `List Nat` and `List Bool` share a `List` object.
- Categorical witnesses currently describe types and functions. Arbitrary mathlib categorical proofs are not automatically recognized.
- Teal means no transitive `sorry` dependency; it is not an audit of every axiom. Yellow status applies to the whole declaration, not individual branches.

If a graph is empty or incomplete, try a narrower module/namespace and check the diagnostics in the inspector. The graph is a supported view of your declarations, not a complete model of all Lean code.

For contributing, testing, or rebuilding demos, see [development instructions](docs/development.md).

### Intrinsic type structure

Type expansion identifies constructor alternatives as coproduct summands and record
fields as product factors, independently of scaffolds. Constructor payloads are
products; a nullary constructor has the empty payload `Unit`. Thus `Nat` expands
as `zero : Unit + succ : Nat`, and inventory `Dispatch` has the distinct `sku` and
`available` factors, both of type `Nat`. Dependent record fields are marked as
dependent rather than presented as an ordinary Cartesian product.

Dropping a matching product/coproduct template onto an existing type reuses its
constructor/field roles and structural maps. **Add summand** or **Add factor**
creates an additional missing role in the draft, with undo/redo support. This is
a proposed extension; the original Lean declaration and its checked components
are preserved, and no new universal property or extended type is claimed checked.
