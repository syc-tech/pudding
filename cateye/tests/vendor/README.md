# Test-only DOM implementation

`linkedom.mjs` is the standalone LinkeDOM worker bundle from https://github.com/WebReflection/linkedom/blob/main/worker.js, retrieved 2026-11-13 (package version 0.18.15). It is used only in Node runtime tests and is not embedded in the executable or viewer.

- Upstream Git blob: `fa7dc792b82e558ed5265cbe5b175e7a859264cf`
- Local SHA-256: `4e0b85a8b821fef4236ae543044ddd15e013bad55c01cdbf7fa0b1025f8530d1`
- License: ISC, in `LICENSE.linkedom`.

This pinned copy keeps tests runnable without npm or network access. It does not implement browser layout; tests stub geometry/computed styles and make no screenshot-fidelity claims.
