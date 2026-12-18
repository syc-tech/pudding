# Developing Cateye

Cateye is built by Pudding's Lake package. Build from the Pudding checkout, then run the tests from
`cateye/`.

## Development and release

```sh
lake build cateye
cd cateye && python3 -m unittest discover -s tests -v
```

Tests cover the Set gallery and universal-property exports, real Lean exports, transitive sorry dependencies, equation-to-constructor routing, a separate Lake consumer, and local SVG saving. DOM tests execute the bundled MathJax and viewer, exercise click/hold/cancel gestures, nested navigation, breadcrumb state restoration, expansion/filtering, and current-view SVG exports. They also cover the browser `location` naming collision and invalid-label fallback. Browser layout should additionally be checked manually before release. The localhost test skips explicitly if the environment forbids socket binding.

Keep Cateye on Pudding's Lean toolchain; Lean's metaprogramming APIs can change between versions.

Embedded viewer assets are declared as Lake input-file dependencies, so HTML, layout, server, or bundled library changes rebuild the executable automatically. Third-party source and license details are in `web/vendor/README.md` and `tests/vendor/README.md`.

After changing core demo sources, run `python3 scripts/update_demos.py` to refresh `web/demos.json`. This preserves the verified optional-library snapshots. To rebuild the mathlib example too, first install its pinned dependencies and run `python3 scripts/update_demos.py --mathlib`. The script rejects exports with incomplete laws or missing upstream proof source.

