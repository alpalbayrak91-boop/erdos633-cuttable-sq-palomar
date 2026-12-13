# Erdős Problem 633 in Lean 4: Every triangle is $n^2$-cuttable into congruent triangles

This repository contains a machine-checked Lean 4 / Mathlib proof of
**`Erdos633.IsCuttable.sq`** from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/2c24ebe7eb2a79b47f9ffcab618cd611c2bc1ea6/FormalConjectures/ErdosProblems/633.lean)
(where it appears with a `sorry` body):

- **`Erdos633.IsCuttable.sq`**: For every nonzero $n \in \mathbb{N}$ and every non-degenerate
  triangle $T$ in $\mathbb{R}^2$, $T$ is $n^2$-cuttable — there exist $n^2$ mutually congruent
  triangles with pairwise disjoint open interiors whose closed interiors cover $T$'s closed
  interior.

Reference: [Erdős Problem #633](https://www.erdosproblems.com/633); A. Soifer,
*How Does One Cut a Triangle?*, 2nd ed., Springer (2009).

## Layout

| File | Content |
|---|---|
| `Challenge.lean` | `Erdos633.IsCuttable` and `Erdos633.IsCuttable.sq`, copied verbatim from `formal-conjectures`, with `sorry` |
| `Solution.lean` | the same declarations with a complete proof |
| `comparator.json` | Comparator configuration (`Erdos633.IsCuttable.sq`; axioms `propext`, `Quot.sound`, `Classical.choice`) |
| `formalization.yaml` | provenance, scope, automation and fidelity metadata (v0.4) |

## Proof outline

`Solution.lean` constructs an explicit barycentric grid dissection of $T$ into $n^2$ congruent
subtriangles, indexed via `Fin (n ^ 2) ≃ Fin n × Fin n` (`finProdFinEquiv.trans (finCongr (sq n).symm)`):

1. **Barycentric homothety pieces (`sqBaryTri`, `sqGridPiece`).**
   Each subtriangle is the image of $T$ under a homothety $p \mapsto v + c p$ (`sqHomothety`) with
   scale $c \in \{+1/n, -1/n\}$, expressed in barycentric coordinates of $T$ (`sqBaryTri_points_comb`).
   For $(a, b) \in \operatorname{Fin} n \times \operatorname{Fin} n$:
   - if $a + b < n$, `sqGridPiece` places an **upward** subtriangle with scale $+1/n$ anchored at
     barycentric offset $((n - 1 - a - b)/n,\; a/n,\; b/n)$;
   - if $a + b \ge n$, letting $i = n - 1 - a$ and $j = n - 1 - b$ (so $i + j + 2 \le n$),
     `sqGridPiece` places a **downward** subtriangle with scale $-1/n$ anchored at
     $((n - 1 - i - j)/n,\; (i + 1)/n,\; (j + 1)/n)$.
2. **Pairwise congruence (`sqGridPiece_congruent`).**
   Because $|{+1/n}| = |{-1/n}|$, `congruent_map_sqHomothety` shows that any two homothetic images
   of $T$ with scales $c_1, c_2$ satisfying $|c_1| = |c_2|$ are congruent (`≅`), so all $n^2$ pieces
   are mutually congruent.
3. **Pairwise disjoint open interiors (`sqGridPiece_pairwise_disjoint`).**
   Using uniqueness of barycentric coordinates on the affine-independent vertices of $T$
   (`sq_barycentric_unique`), `sqGridPiece_interior_bary` characterizes the open interior of every
   upward and downward piece by strict inequalities on $(n w_1, n w_2, n (w_1 + w_2))$. If two pieces
   share an interior point $p$, `sq_nat_eq_of_open_unit_overlap` forces their integer cell indices
   $(i, j)$ to coincide, while the diagonal inequality $n(w_1 + w_2) < i + j + 1$ (upward) vs.
   $i + j + 1 < n(w_1 + w_2)$ (downward) separates upward and downward pieces in the same cell.
4. **Exact covering of `T.closedInterior` (`sqGridPiece_union_closedInterior`).**
   Every piece's closed interior lies in `T.closedInterior` (`sqGridPiece_closedInterior_subset`).
   Conversely, for any $p \in T.\text{closedInterior}$ with barycentric weights $(w_0, w_1, w_2)$,
   handling the two corner cases $w_1 = 1$ and $w_2 = 1$ directly and otherwise taking
   $i = \lfloor n w_1 \rfloor$ and $j = \lfloor n w_2 \rfloor$ assigns $p$ to an upward piece
   (`mem_upGridPiece_of_bary`) when $i + j = n$ or $n(w_1 + w_2) \le i + j + 1$, and to the
   corresponding downward piece (`mem_downGridPiece_of_bary`) when $n(w_1 + w_2) > i + j + 1$.

## Checking

```
lake exe cache get
lake build
```

Palomar's Comparator check (Lean default kernel, NanoDa, con-ron) accepts `Solution` against
`Challenge` with Lean `v4.37.0-rc1` and Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`.

## Provenance

The Lean proofs were written by AI agents (Gemini and Claude) under the direction of the
maintainer and mechanically checked; no human has reviewed the proof line by line. See
`formalization.yaml`. Licence: Apache-2.0.
