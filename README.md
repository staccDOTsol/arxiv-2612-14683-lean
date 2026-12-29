> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# arxiv-2612-14683-lean

Standalone, zero-import Lean `4.37.1` companion formalization for `arXiv:2612.14683` (`google-deepmind/formal-conjectures#12774`): *"Intersection of a longest path and a longest cycle"* (Xingzhi Zhan, 2026).

- **File:** `Arxiv2612_14683.lean` (`406` lines, `17,793` bytes)
- **SHA256:** `757d67ed170e5b55cd01f7ca5957145e956c769352a1045eecb93d23dda3dd8e`
- **Dependencies:** None (zero Mathlib, zero Std, zero `set_option`, zero `sorry` placeholders, zero `native_decide`)
- **Author:** [@staccoverflow](https://x.com/staccoverflow)
- **License:** MIT

## Build & Verify

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Arxiv2612_14683.lean
```

Compiles with exit code `0`, `0` errors, `0` warnings.

## Proved Theorems (`namespace Arxiv2612_14683`)

Formalizes the complete bipartite sharpness family `K_{k, 2k+1}` on vertex set `BipVert k = Sum (Fin k) (Fin (2 * k + 1))`.

### `[propext, Classical.choice]` (`2/6`)
- `bipAdj_symm`: adjacency is symmetric.
- `bipAdj_irrefl`: adjacency is irreflexive.

### Standard 3 Axioms `[propext, Classical.choice, Quot.sound]` (`4/6`)
- `path_vertices_le`: every simple path in `K_{k, 2k+1}` has at most `2 * k + 1` vertices (length `<= 2 * k`).
- `cycle_vertices_le`: every simple cycle in `K_{k, 2k+1}` has at most `2 * k` vertices (length `<= 2 * k`).
- `k_connected_bip`: for all `k >= 1`, removing any list `S` with `S.length < k` leaves at least one vertex in each side (so surviving vertices stay connected by walks of length `<= 2`).
- `k2_sharp_exact`: concrete `k = 2` (`K_{2, 5}`) witness with cycle `C2` (`4` vertices), path `P2` (`5` vertices), and exact intersection size `2`.

*(Docstring note: the inline comment above `k2_sharp_exact` states `0` axioms; `#print axioms` reports the standard 3 axioms `[propext, Classical.choice, Quot.sound]`. The audited `.lean` file is kept byte-for-byte unchanged.)*

## Scope (Honest)

The general conjecture `|V(P) ∩ V(C)| >= k` for all `k >= 8` remains open.
