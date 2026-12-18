# Demo guide

[Getting started](../README.md)

## Set demo gallery

The normal project viewer includes a **View** selector with the current project and all bundled demos. The current project opens first; demos are available without a separate command or network access. `--demos` opens a gallery-only view.

Stop an older server once (Ctrl-C), then run:

```sh
lake exe cateye --demos --serve
```

Open `http://127.0.0.1:8765` and use **View** in the toolbar. All ten graphs are embedded locally; selecting a demo requires no network request. The selector resets navigation and filters so each example opens at its root. The original request/proof example remains available.

| Demo | Objects and maps | Source |
| --- | --- | --- |
| Lens · Nested profile | Account/address/city lenses and their lawful composition, with an external receipt map | [Demos/Lens.lean](../Demos/Lens.lean) |
| Lens · Inventory | A quantity lens in a delivery/dispatch workflow; updates preserve SKU and reservations | [Demos/InventoryLens.lean](../Demos/InventoryLens.lean) |
| Product | A two-element A, a three-element B, all six pairs in A × B, two projections, and the pairing map from X | [Demos/Product.lean](../Demos/Product.lean) |
| Coproduct | The five-element **tagged disjoint union** A + B, two injections, and the copairing map to Z | [Demos/Coproduct.lean](../Demos/Coproduct.lean) |
| Riemann hypothesis · Alpöge | The zeta and real-part maps, the final Lean proof declarations, and the mathlib statement | [Proof source](https://github.com/leanprover-community/riemann-hypothesis/blob/8f558a8848a80dac6851a00a95ca477ff403e922/src/Main.lean#L4) · [Community verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) |
| Mathlib · Banach fixed-point theorem | Unchanged theorem context: one space and its contraction; original existence/convergence/error-bound proof and supporting lemmas | [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Topology/MetricSpace/Contracting.lean) |
| Mathlib · Schröder–Bernstein | Two infinite sets, injections, and an equivalence obtained from the original mathlib proof; the inspector includes upstream theorem source | [examples/mathlib/ProofDemos.lean](../examples/mathlib/ProofDemos.lean) |
| Euclidean algorithm | Infinite types and actual functions; commuting laws reuse Lean’s original `Nat.gcd_rec`, `Nat.gcd_comm`, and `Nat.gcd_mul_left` proofs | [Demos/Euclid.lean](../Demos/Euclid.lean) |
| Exponential | All nine functions in B^A, evaluation, a curried map Λf, and its evaluation triangle | [Demos/Exponential.lean](../Demos/Exponential.lean) |

Here **Set** means the category of sets and functions. Lean types represent sets; these finite examples do not depend on mathlib's predicate-based `Set` type. The exponential is represented by a table with one B-valued output for each of A's two elements. Lean proves that this is equivalent to the complete function type A → B, as well as curry/uncurry inverse and uniqueness laws.

The root inspector lists **Lean-checked laws**: six for products, six for coproducts, and nine for exponentials. These include universal properties for an arbitrary test type T, beyond the concrete X/Z used to draw the examples. The 21 new proofs and all new diagram arrows are free of `sorry`. Generic higher-order curry/uncurry functions are represented by their laws; the concrete transpose X → B^A is the arrow shown in the graph.

Click a product to inspect its components, a coproduct to inspect its tagged summands, or the exponential to inspect its two output fields. Navigation, hold-to-expand, LaTeX labels, and current-view SVG saving work in every example. Reset returns to the selected demo's overview and law list.

To generate the whole gallery without a server, omit `--serve`. To generate a single example:

```sh
lake exe cateye Demos.Product Demos.Product --output .cateye/product
lake exe cateye Demos.Coproduct Demos.Coproduct --output .cateye/coproduct
lake exe cateye Demos.Exponential Demos.Exponential --output .cateye/exponential
```

With the current server running, regenerate the same output directory in a second terminal (`lake exe cateye --demos`) and refresh the browser. The server rereads `index.html` per request. Restart the server when updating the server implementation itself.

## Larger mathlib example

[examples/mathlib](../examples/mathlib/README.md) pins mathlib to v4.35.0 and prepares a categorical adapter for the original Schröder–Bernstein theorem. Its graph has types as objects and injections/equivalence maps as arrows. Its verified export is included in the offline View selector, including the original proof source and exact mathlib revision. Browsing it needs no mathlib installation. Rebuilding its proof requires the optional project’s pinned mathlib installation. This remains a categorical diagram, not a theorem-dependency view.

The bundled Euclidean example already uses checked, unchanged upstream Lean library theorems. Open a law in the inspector to read the source of its directly referenced theorem evidence. These supporting proofs never become categorical nodes or arrows.
