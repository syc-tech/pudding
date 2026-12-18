# Bundled renderer

`tex-svg-3.2.2.js` is the unmodified MathJax 3.2.2 combined TeX/SVG browser bundle, with a final newline added.

- Source: https://github.com/mathjax/MathJax/blob/3.2.2/es5/tex-svg.js
- Upstream Git blob: `aed2086b6c27920ec2c15399cf6d773b33c892b3`
- Local SHA-256: `3980954338a97dc0c2bbf6d69e0ffb5f8bb3a5f81a06b337c888e7a6a2fb7151`
- License: Apache-2.0, in `LICENSE.MathJax`.

The executable embeds this file. Rendering does not download MathJax, fonts, or extension packages. Configuration and graph integration live in `../index.html`.

## Lean standard-library source excerpts

The offline demo data includes source excerpts from Lean v4.35.0, including
`Init/Prelude.lean` and `Init/Data/Nat/Gcd.lean`, retrieved through Lean's declaration
ranges. The original proof implementations are imported unchanged; the Euclidean
example adds new categorical adapters around them.

- Source: https://github.com/leanprover/lean4/tree/v4.35.0/src/Init
- GCD source blob: `6b3ac409cc1ed8775644c5c6a00a1a59f96fac2b`
- GCD copyright: Copyright (c) 2021 Microsoft Corporation.
- GCD authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Markus Himmel.
- License: Apache-2.0, included in `LICENSE.Lean`.

## Mathlib proof source excerpts

The offline Schröder–Bernstein demo contains source excerpts exported from the
unchanged mathlib v4.35.0 proof. The original implementation is imported and
checked in `examples/mathlib`; the displayed maps are defined by our adapter.

- Source: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean
- Copyright (c) 2017 Johannes Hölzl. Authors: Johannes Hölzl, Mario Carneiro.
- License: Apache-2.0, included in `LICENSE.Mathlib`.
- Other included mathlib excerpts retain their declaration names and source paths.
