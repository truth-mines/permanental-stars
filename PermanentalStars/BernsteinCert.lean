module

public import PermanentalStars.CentralBlock

/-!
# Kernel-Verified Integer Bernstein Certificate for the `Ω_3` Transposition Edge

This module formalizes the 172-leaf, 10,320-coefficient integer-scaled Bernstein subdivision
certificate certifying `0 ≤ endpointPoly` on the three base faces without using `native_decide`.

Each cell stores 60 exact integer-scaled bidegree-`(3, 2)` Bernstein coefficients over a
tetrahedron × interval. Every subdivision step clears denominators by multiplying by a positive
integer (`4` for interval bisection in `c`, `8` for tetrahedral edge bisection), so the recursive
certificate checker `checkTree` performs pure integer arithmetic and is verified directly in the
Lean kernel via `decide` (standard axioms only).

Main exports:
* `endpointPoly_nonneg_face00`: `0 ≤ endpointPoly (v, r, s, h) c` on the `a_{0,0} = 0` face for
  all `c ∈ [0, 7/8]`.
* `endpointPoly_nonneg_face01`: `0 ≤ endpointPoly (v, r, s, h) c` on the `a_{0,1} = 0` face for
  all `c ∈ [0, 7/8]`.
* `endpointPoly_nonneg_face22`: `0 ≤ endpointPoly (v, r, s, h) c` on the `a_{2,2} = 0` face for
  all `c ∈ [0, 7/8]`.
-/

set_option autoImplicit false

namespace PermanentalStars

/-! ### Bidegree-`(3, 2)` Bernstein cell data structure and integer subdivision -/

/-- Three quadratic Bernstein coefficients `(b0, b1, b2)` on `[0, 1]`. -/
private structure TripleCoeffs (α : Type) where
  b0 : α
  b1 : α
  b2 : α

/-- Twenty Bernstein coefficient slots indexed by sorted triples `(i ≤ j ≤ k)` in `{0, 1, 2, 3}`. -/
private structure Cell (α : Type) where
  c000 : α
  c001 : α
  c002 : α
  c003 : α
  c011 : α
  c012 : α
  c013 : α
  c022 : α
  c023 : α
  c033 : α
  c111 : α
  c112 : α
  c113 : α
  c122 : α
  c123 : α
  c133 : α
  c222 : α
  c223 : α
  c233 : α
  c333 : α

/-- The six undirected edges of the reference tetrahedron. -/
private inductive Edge
  | e01 | e02 | e03 | e12 | e13 | e23

/-- Binary subdivision tree over a tetrahedron × interval Bernstein cell. -/
private inductive CertTree
  | leaf
  | splitC (left right : CertTree)
  | splitE (e : Edge) (left right : CertTree)

private def tadd (x y : TripleCoeffs Int) : TripleCoeffs Int :=
  ⟨x.b0 + y.b0, x.b1 + y.b1, x.b2 + y.b2⟩

private def tmul (k : Int) (x : TripleCoeffs Int) : TripleCoeffs Int :=
  ⟨k * x.b0, k * x.b1, k * x.b2⟩

private def tnonneg (x : TripleCoeffs Int) : Bool :=
  decide (0 ≤ x.b0) && decide (0 ≤ x.b1) && decide (0 ≤ x.b2)

private def tsplitL (x : TripleCoeffs Int) : TripleCoeffs Int :=
  ⟨4 * x.b0, 2 * (x.b0 + x.b1), x.b0 + 2 * x.b1 + x.b2⟩

private def tsplitR (x : TripleCoeffs Int) : TripleCoeffs Int :=
  ⟨x.b0 + 2 * x.b1 + x.b2, 2 * (x.b1 + x.b2), 4 * x.b2⟩

private def mapCell {α β : Type} (f : α → β) (C : Cell α) : Cell β where

  c000 := f C.c000
  c001 := f C.c001
  c002 := f C.c002
  c003 := f C.c003
  c011 := f C.c011
  c012 := f C.c012
  c013 := f C.c013
  c022 := f C.c022
  c023 := f C.c023
  c033 := f C.c033
  c111 := f C.c111
  c112 := f C.c112
  c113 := f C.c113
  c122 := f C.c122
  c123 := f C.c123
  c133 := f C.c133
  c222 := f C.c222
  c223 := f C.c223
  c233 := f C.c233
  c333 := f C.c333

private def cellNonneg (C : Cell (TripleCoeffs Int)) : Bool :=

  tnonneg C.c000 &&
  tnonneg C.c001 &&
  tnonneg C.c002 &&
  tnonneg C.c003 &&
  tnonneg C.c011 &&
  tnonneg C.c012 &&
  tnonneg C.c013 &&
  tnonneg C.c022 &&
  tnonneg C.c023 &&
  tnonneg C.c033 &&
  tnonneg C.c111 &&
  tnonneg C.c112 &&
  tnonneg C.c113 &&
  tnonneg C.c122 &&
  tnonneg C.c123 &&
  tnonneg C.c133 &&
  tnonneg C.c222 &&
  tnonneg C.c223 &&
  tnonneg C.c233 &&
  tnonneg C.c333

private def splitCLeft (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) :=
  mapCell tsplitL C

private def splitCRight (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) :=
  mapCell tsplitR C

private def replaceHalf_01 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tadd (tadd (tadd C.c000 (tmul 3 C.c001)) (tmul 3 C.c011)) C.c111
  c001 := tmul 2 (tadd (tadd C.c001 (tmul 2 C.c011)) C.c111)
  c002 := tmul 2 (tadd (tadd C.c002 (tmul 2 C.c012)) C.c112)
  c003 := tmul 2 (tadd (tadd C.c003 (tmul 2 C.c013)) C.c113)
  c011 := tmul 4 (tadd C.c011 C.c111)
  c012 := tmul 4 (tadd C.c012 C.c112)
  c013 := tmul 4 (tadd C.c013 C.c113)
  c022 := tmul 4 (tadd C.c022 C.c122)
  c023 := tmul 4 (tadd C.c023 C.c123)
  c033 := tmul 4 (tadd C.c033 C.c133)
  c111 := tmul 8 C.c111
  c112 := tmul 8 C.c112
  c113 := tmul 8 C.c113
  c122 := tmul 8 C.c122
  c123 := tmul 8 C.c123
  c133 := tmul 8 C.c133
  c222 := tmul 8 C.c222
  c223 := tmul 8 C.c223
  c233 := tmul 8 C.c233
  c333 := tmul 8 C.c333
private def replaceHalf_10 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 4 (tadd C.c001 C.c000)
  c002 := tmul 8 C.c002
  c003 := tmul 8 C.c003
  c011 := tmul 2 (tadd (tadd C.c011 (tmul 2 C.c001)) C.c000)
  c012 := tmul 4 (tadd C.c012 C.c002)
  c013 := tmul 4 (tadd C.c013 C.c003)
  c022 := tmul 8 C.c022
  c023 := tmul 8 C.c023
  c033 := tmul 8 C.c033
  c111 := tadd (tadd (tadd C.c111 (tmul 3 C.c011)) (tmul 3 C.c001)) C.c000
  c112 := tmul 2 (tadd (tadd C.c112 (tmul 2 C.c012)) C.c002)
  c113 := tmul 2 (tadd (tadd C.c113 (tmul 2 C.c013)) C.c003)
  c122 := tmul 4 (tadd C.c122 C.c022)
  c123 := tmul 4 (tadd C.c123 C.c023)
  c133 := tmul 4 (tadd C.c133 C.c033)
  c222 := tmul 8 C.c222
  c223 := tmul 8 C.c223
  c233 := tmul 8 C.c233
  c333 := tmul 8 C.c333
private def replaceHalf_02 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tadd (tadd (tadd C.c000 (tmul 3 C.c002)) (tmul 3 C.c022)) C.c222
  c001 := tmul 2 (tadd (tadd C.c001 (tmul 2 C.c012)) C.c122)
  c002 := tmul 2 (tadd (tadd C.c002 (tmul 2 C.c022)) C.c222)
  c003 := tmul 2 (tadd (tadd C.c003 (tmul 2 C.c023)) C.c223)
  c011 := tmul 4 (tadd C.c011 C.c112)
  c012 := tmul 4 (tadd C.c012 C.c122)
  c013 := tmul 4 (tadd C.c013 C.c123)
  c022 := tmul 4 (tadd C.c022 C.c222)
  c023 := tmul 4 (tadd C.c023 C.c223)
  c033 := tmul 4 (tadd C.c033 C.c233)
  c111 := tmul 8 C.c111
  c112 := tmul 8 C.c112
  c113 := tmul 8 C.c113
  c122 := tmul 8 C.c122
  c123 := tmul 8 C.c123
  c133 := tmul 8 C.c133
  c222 := tmul 8 C.c222
  c223 := tmul 8 C.c223
  c233 := tmul 8 C.c233
  c333 := tmul 8 C.c333
private def replaceHalf_20 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 8 C.c001
  c002 := tmul 4 (tadd C.c002 C.c000)
  c003 := tmul 8 C.c003
  c011 := tmul 8 C.c011
  c012 := tmul 4 (tadd C.c012 C.c001)
  c013 := tmul 8 C.c013
  c022 := tmul 2 (tadd (tadd C.c022 (tmul 2 C.c002)) C.c000)
  c023 := tmul 4 (tadd C.c023 C.c003)
  c033 := tmul 8 C.c033
  c111 := tmul 8 C.c111
  c112 := tmul 4 (tadd C.c112 C.c011)
  c113 := tmul 8 C.c113
  c122 := tmul 2 (tadd (tadd C.c122 (tmul 2 C.c012)) C.c001)
  c123 := tmul 4 (tadd C.c123 C.c013)
  c133 := tmul 8 C.c133
  c222 := tadd (tadd (tadd C.c222 (tmul 3 C.c022)) (tmul 3 C.c002)) C.c000
  c223 := tmul 2 (tadd (tadd C.c223 (tmul 2 C.c023)) C.c003)
  c233 := tmul 4 (tadd C.c233 C.c033)
  c333 := tmul 8 C.c333
private def replaceHalf_03 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tadd (tadd (tadd C.c000 (tmul 3 C.c003)) (tmul 3 C.c033)) C.c333
  c001 := tmul 2 (tadd (tadd C.c001 (tmul 2 C.c013)) C.c133)
  c002 := tmul 2 (tadd (tadd C.c002 (tmul 2 C.c023)) C.c233)
  c003 := tmul 2 (tadd (tadd C.c003 (tmul 2 C.c033)) C.c333)
  c011 := tmul 4 (tadd C.c011 C.c113)
  c012 := tmul 4 (tadd C.c012 C.c123)
  c013 := tmul 4 (tadd C.c013 C.c133)
  c022 := tmul 4 (tadd C.c022 C.c223)
  c023 := tmul 4 (tadd C.c023 C.c233)
  c033 := tmul 4 (tadd C.c033 C.c333)
  c111 := tmul 8 C.c111
  c112 := tmul 8 C.c112
  c113 := tmul 8 C.c113
  c122 := tmul 8 C.c122
  c123 := tmul 8 C.c123
  c133 := tmul 8 C.c133
  c222 := tmul 8 C.c222
  c223 := tmul 8 C.c223
  c233 := tmul 8 C.c233
  c333 := tmul 8 C.c333
private def replaceHalf_30 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 8 C.c001
  c002 := tmul 8 C.c002
  c003 := tmul 4 (tadd C.c003 C.c000)
  c011 := tmul 8 C.c011
  c012 := tmul 8 C.c012
  c013 := tmul 4 (tadd C.c013 C.c001)
  c022 := tmul 8 C.c022
  c023 := tmul 4 (tadd C.c023 C.c002)
  c033 := tmul 2 (tadd (tadd C.c033 (tmul 2 C.c003)) C.c000)
  c111 := tmul 8 C.c111
  c112 := tmul 8 C.c112
  c113 := tmul 4 (tadd C.c113 C.c011)
  c122 := tmul 8 C.c122
  c123 := tmul 4 (tadd C.c123 C.c012)
  c133 := tmul 2 (tadd (tadd C.c133 (tmul 2 C.c013)) C.c001)
  c222 := tmul 8 C.c222
  c223 := tmul 4 (tadd C.c223 C.c022)
  c233 := tmul 2 (tadd (tadd C.c233 (tmul 2 C.c023)) C.c002)
  c333 := tadd (tadd (tadd C.c333 (tmul 3 C.c033)) (tmul 3 C.c003)) C.c000
private def replaceHalf_12 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 4 (tadd C.c001 C.c002)
  c002 := tmul 8 C.c002
  c003 := tmul 8 C.c003
  c011 := tmul 2 (tadd (tadd C.c011 (tmul 2 C.c012)) C.c022)
  c012 := tmul 4 (tadd C.c012 C.c022)
  c013 := tmul 4 (tadd C.c013 C.c023)
  c022 := tmul 8 C.c022
  c023 := tmul 8 C.c023
  c033 := tmul 8 C.c033
  c111 := tadd (tadd (tadd C.c111 (tmul 3 C.c112)) (tmul 3 C.c122)) C.c222
  c112 := tmul 2 (tadd (tadd C.c112 (tmul 2 C.c122)) C.c222)
  c113 := tmul 2 (tadd (tadd C.c113 (tmul 2 C.c123)) C.c223)
  c122 := tmul 4 (tadd C.c122 C.c222)
  c123 := tmul 4 (tadd C.c123 C.c223)
  c133 := tmul 4 (tadd C.c133 C.c233)
  c222 := tmul 8 C.c222
  c223 := tmul 8 C.c223
  c233 := tmul 8 C.c233
  c333 := tmul 8 C.c333
private def replaceHalf_21 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 8 C.c001
  c002 := tmul 4 (tadd C.c002 C.c001)
  c003 := tmul 8 C.c003
  c011 := tmul 8 C.c011
  c012 := tmul 4 (tadd C.c012 C.c011)
  c013 := tmul 8 C.c013
  c022 := tmul 2 (tadd (tadd C.c022 (tmul 2 C.c012)) C.c011)
  c023 := tmul 4 (tadd C.c023 C.c013)
  c033 := tmul 8 C.c033
  c111 := tmul 8 C.c111
  c112 := tmul 4 (tadd C.c112 C.c111)
  c113 := tmul 8 C.c113
  c122 := tmul 2 (tadd (tadd C.c122 (tmul 2 C.c112)) C.c111)
  c123 := tmul 4 (tadd C.c123 C.c113)
  c133 := tmul 8 C.c133
  c222 := tadd (tadd (tadd C.c222 (tmul 3 C.c122)) (tmul 3 C.c112)) C.c111
  c223 := tmul 2 (tadd (tadd C.c223 (tmul 2 C.c123)) C.c113)
  c233 := tmul 4 (tadd C.c233 C.c133)
  c333 := tmul 8 C.c333
private def replaceHalf_13 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 4 (tadd C.c001 C.c003)
  c002 := tmul 8 C.c002
  c003 := tmul 8 C.c003
  c011 := tmul 2 (tadd (tadd C.c011 (tmul 2 C.c013)) C.c033)
  c012 := tmul 4 (tadd C.c012 C.c023)
  c013 := tmul 4 (tadd C.c013 C.c033)
  c022 := tmul 8 C.c022
  c023 := tmul 8 C.c023
  c033 := tmul 8 C.c033
  c111 := tadd (tadd (tadd C.c111 (tmul 3 C.c113)) (tmul 3 C.c133)) C.c333
  c112 := tmul 2 (tadd (tadd C.c112 (tmul 2 C.c123)) C.c233)
  c113 := tmul 2 (tadd (tadd C.c113 (tmul 2 C.c133)) C.c333)
  c122 := tmul 4 (tadd C.c122 C.c223)
  c123 := tmul 4 (tadd C.c123 C.c233)
  c133 := tmul 4 (tadd C.c133 C.c333)
  c222 := tmul 8 C.c222
  c223 := tmul 8 C.c223
  c233 := tmul 8 C.c233
  c333 := tmul 8 C.c333
private def replaceHalf_31 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 8 C.c001
  c002 := tmul 8 C.c002
  c003 := tmul 4 (tadd C.c003 C.c001)
  c011 := tmul 8 C.c011
  c012 := tmul 8 C.c012
  c013 := tmul 4 (tadd C.c013 C.c011)
  c022 := tmul 8 C.c022
  c023 := tmul 4 (tadd C.c023 C.c012)
  c033 := tmul 2 (tadd (tadd C.c033 (tmul 2 C.c013)) C.c011)
  c111 := tmul 8 C.c111
  c112 := tmul 8 C.c112
  c113 := tmul 4 (tadd C.c113 C.c111)
  c122 := tmul 8 C.c122
  c123 := tmul 4 (tadd C.c123 C.c112)
  c133 := tmul 2 (tadd (tadd C.c133 (tmul 2 C.c113)) C.c111)
  c222 := tmul 8 C.c222
  c223 := tmul 4 (tadd C.c223 C.c122)
  c233 := tmul 2 (tadd (tadd C.c233 (tmul 2 C.c123)) C.c112)
  c333 := tadd (tadd (tadd C.c333 (tmul 3 C.c133)) (tmul 3 C.c113)) C.c111
private def replaceHalf_23 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 8 C.c001
  c002 := tmul 4 (tadd C.c002 C.c003)
  c003 := tmul 8 C.c003
  c011 := tmul 8 C.c011
  c012 := tmul 4 (tadd C.c012 C.c013)
  c013 := tmul 8 C.c013
  c022 := tmul 2 (tadd (tadd C.c022 (tmul 2 C.c023)) C.c033)
  c023 := tmul 4 (tadd C.c023 C.c033)
  c033 := tmul 8 C.c033
  c111 := tmul 8 C.c111
  c112 := tmul 4 (tadd C.c112 C.c113)
  c113 := tmul 8 C.c113
  c122 := tmul 2 (tadd (tadd C.c122 (tmul 2 C.c123)) C.c133)
  c123 := tmul 4 (tadd C.c123 C.c133)
  c133 := tmul 8 C.c133
  c222 := tadd (tadd (tadd C.c222 (tmul 3 C.c223)) (tmul 3 C.c233)) C.c333
  c223 := tmul 2 (tadd (tadd C.c223 (tmul 2 C.c233)) C.c333)
  c233 := tmul 4 (tadd C.c233 C.c333)
  c333 := tmul 8 C.c333
private def replaceHalf_32 (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) where
  c000 := tmul 8 C.c000
  c001 := tmul 8 C.c001
  c002 := tmul 8 C.c002
  c003 := tmul 4 (tadd C.c003 C.c002)
  c011 := tmul 8 C.c011
  c012 := tmul 8 C.c012
  c013 := tmul 4 (tadd C.c013 C.c012)
  c022 := tmul 8 C.c022
  c023 := tmul 4 (tadd C.c023 C.c022)
  c033 := tmul 2 (tadd (tadd C.c033 (tmul 2 C.c023)) C.c022)
  c111 := tmul 8 C.c111
  c112 := tmul 8 C.c112
  c113 := tmul 4 (tadd C.c113 C.c112)
  c122 := tmul 8 C.c122
  c123 := tmul 4 (tadd C.c123 C.c122)
  c133 := tmul 2 (tadd (tadd C.c133 (tmul 2 C.c123)) C.c122)
  c222 := tmul 8 C.c222
  c223 := tmul 4 (tadd C.c223 C.c222)
  c233 := tmul 2 (tadd (tadd C.c233 (tmul 2 C.c223)) C.c222)
  c333 := tadd (tadd (tadd C.c333 (tmul 3 C.c233)) (tmul 3 C.c223)) C.c222

private def splitEdgeLeft (e : Edge) (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) :=
  match e with
  | .e01 => replaceHalf_01 C
  | .e02 => replaceHalf_02 C
  | .e03 => replaceHalf_03 C
  | .e12 => replaceHalf_12 C
  | .e13 => replaceHalf_13 C
  | .e23 => replaceHalf_23 C

private def splitEdgeRight (e : Edge) (C : Cell (TripleCoeffs Int)) : Cell (TripleCoeffs Int) :=
  match e with
  | .e01 => replaceHalf_10 C
  | .e02 => replaceHalf_20 C
  | .e03 => replaceHalf_30 C
  | .e12 => replaceHalf_21 C
  | .e13 => replaceHalf_31 C
  | .e23 => replaceHalf_32 C

/-- Pure integer kernel checker for a Bernstein subdivision tree. -/
private def checkTree (C : Cell (TripleCoeffs Int)) : CertTree → Bool
  | .leaf => cellNonneg C
  | .splitC l r => checkTree (splitCLeft C) l && checkTree (splitCRight C) r
  | .splitE e l r => checkTree (splitEdgeLeft e C) l && checkTree (splitEdgeRight e C) r

/-! ### Real Bernstein evaluation and soundness of `checkTree` -/

private def evalTriple (x : TripleCoeffs Int) (u : ℝ) : ℝ :=
  (x.b0 : ℝ) * (1 - u) ^ 2 + 2 * (x.b1 : ℝ) * u * (1 - u) + (x.b2 : ℝ) * u ^ 2

private lemma evalTriple_tadd (x y : TripleCoeffs Int) (u : ℝ) :
    evalTriple (tadd x y) u = evalTriple x u + evalTriple y u := by
  unfold evalTriple tadd; push_cast; ring

private lemma evalTriple_tmul (k : Int) (x : TripleCoeffs Int) (u : ℝ) :
    evalTriple (tmul k x) u = (k : ℝ) * evalTriple x u := by
  unfold evalTriple tmul; push_cast; ring

private lemma evalTriple_tsplitL (x : TripleCoeffs Int) (u : ℝ) :
    evalTriple (tsplitL x) (2 * u) = 4 * evalTriple x u := by
  unfold evalTriple tsplitL; push_cast; ring

private lemma evalTriple_tsplitR (x : TripleCoeffs Int) (u : ℝ) :
    evalTriple (tsplitR x) (2 * u - 1) = 4 * evalTriple x u := by
  unfold evalTriple tsplitR; push_cast; ring

private lemma evalTriple_nonneg {x : TripleCoeffs Int} (hx : tnonneg x = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ evalTriple x u := by
  simp only [tnonneg, Bool.and_eq_true, decide_eq_true_eq] at hx
  have h0 : (0 : ℝ) ≤ (x.b0 : ℝ) := by exact_mod_cast hx.1.1
  have h1 : (0 : ℝ) ≤ (x.b1 : ℝ) := by exact_mod_cast hx.1.2
  have h2 : (0 : ℝ) ≤ (x.b2 : ℝ) := by exact_mod_cast hx.2
  unfold evalTriple
  have h1mu : 0 ≤ 1 - u := by linarith
  positivity

private def evalTetra (F : Cell ℝ) (w0 w1 w2 w3 : ℝ) : ℝ :=

  1 * (w0 * w0 * w0) * F.c000 +
  3 * (w0 * w0 * w1) * F.c001 +
  3 * (w0 * w0 * w2) * F.c002 +
  3 * (w0 * w0 * w3) * F.c003 +
  3 * (w0 * w1 * w1) * F.c011 +
  6 * (w0 * w1 * w2) * F.c012 +
  6 * (w0 * w1 * w3) * F.c013 +
  3 * (w0 * w2 * w2) * F.c022 +
  6 * (w0 * w2 * w3) * F.c023 +
  3 * (w0 * w3 * w3) * F.c033 +
  1 * (w1 * w1 * w1) * F.c111 +
  3 * (w1 * w1 * w2) * F.c112 +
  3 * (w1 * w1 * w3) * F.c113 +
  3 * (w1 * w2 * w2) * F.c122 +
  6 * (w1 * w2 * w3) * F.c123 +
  3 * (w1 * w3 * w3) * F.c133 +
  1 * (w2 * w2 * w2) * F.c222 +
  3 * (w2 * w2 * w3) * F.c223 +
  3 * (w2 * w3 * w3) * F.c233 +
  1 * (w3 * w3 * w3) * F.c333

private def evalCell (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) : ℝ :=
  evalTetra (mapCell (fun t ↦ evalTriple t u) C) w0 w1 w2 w3

private lemma evalCell_nonneg_of_cellNonneg {C : Cell (TripleCoeffs Int)}
    (hC : cellNonneg C = true) {w0 w1 w2 w3 u : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ evalCell C w0 w1 w2 w3 u := by
  simp only [cellNonneg, Bool.and_eq_true] at hC
  rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h000, h001⟩, h002⟩, h003⟩, h011⟩, h012⟩, h013⟩, h022⟩,
    h023⟩, h033⟩, h111⟩, h112⟩, h113⟩, h122⟩, h123⟩, h133⟩, h222⟩, h223⟩, h233⟩, h333⟩
  unfold evalCell evalTetra mapCell
  have := evalTriple_nonneg h000 hu0 hu1
  have := evalTriple_nonneg h001 hu0 hu1
  have := evalTriple_nonneg h002 hu0 hu1
  have := evalTriple_nonneg h003 hu0 hu1
  have := evalTriple_nonneg h011 hu0 hu1
  have := evalTriple_nonneg h012 hu0 hu1
  have := evalTriple_nonneg h013 hu0 hu1
  have := evalTriple_nonneg h022 hu0 hu1
  have := evalTriple_nonneg h023 hu0 hu1
  have := evalTriple_nonneg h033 hu0 hu1
  have := evalTriple_nonneg h111 hu0 hu1
  have := evalTriple_nonneg h112 hu0 hu1
  have := evalTriple_nonneg h113 hu0 hu1
  have := evalTriple_nonneg h122 hu0 hu1
  have := evalTriple_nonneg h123 hu0 hu1
  have := evalTriple_nonneg h133 hu0 hu1
  have := evalTriple_nonneg h222 hu0 hu1
  have := evalTriple_nonneg h223 hu0 hu1
  have := evalTriple_nonneg h233 hu0 hu1
  have := evalTriple_nonneg h333 hu0 hu1
  positivity

private lemma evalCell_splitCLeft (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (splitCLeft C) w0 w1 w2 w3 (2 * u) = 4 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra splitCLeft mapCell
  simp only [evalTriple_tsplitL]
  ring

private lemma evalCell_splitCRight (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (splitCRight C) w0 w1 w2 w3 (2 * u - 1) = 4 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra splitCRight mapCell
  simp only [evalTriple_tsplitR]
  ring

private lemma evalCell_replaceHalf_01 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_01 C) (2 * w0) (w1 - w0) w2 w3 u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_01 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_10 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_10 C) (w0 - w1) (2 * w1) w2 w3 u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_10 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_02 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_02 C) (2 * w0) w1 (w2 - w0) w3 u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_02 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_20 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_20 C) (w0 - w2) w1 (2 * w2) w3 u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_20 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_03 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_03 C) (2 * w0) w1 w2 (w3 - w0) u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_03 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_30 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_30 C) (w0 - w3) w1 w2 (2 * w3) u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_30 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_12 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_12 C) w0 (2 * w1) (w2 - w1) w3 u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_12 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_21 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_21 C) w0 (w1 - w2) (2 * w2) w3 u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_21 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_13 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_13 C) w0 (2 * w1) w2 (w3 - w1) u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_13 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_31 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_31 C) w0 (w1 - w3) w2 (2 * w3) u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_31 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_23 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_23 C) w0 w1 (2 * w2) (w3 - w2) u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_23 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring

private lemma evalCell_replaceHalf_32 (C : Cell (TripleCoeffs Int)) (w0 w1 w2 w3 u : ℝ) :
    evalCell (replaceHalf_32 C) w0 w1 (w2 - w3) (2 * w3) u = 8 * evalCell C w0 w1 w2 w3 u := by
  unfold evalCell evalTetra replaceHalf_32 mapCell
  simp only [evalTriple_tadd, evalTriple_tmul, Int.cast_ofNat]
  ring


/-- Structural soundness of `checkTree`: if `checkTree C t = true`, then `evalCell C ≥ 0` on the
entire product of the standard 3-simplex and `[0, 1]`. -/
private theorem evalCell_nonneg_of_checkTree {t : CertTree} {C : Cell (TripleCoeffs Int)}
    (h : checkTree C t = true) {w0 w1 w2 w3 u : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ evalCell C w0 w1 w2 w3 u := by
  induction t generalizing C w0 w1 w2 w3 u with
  | leaf =>
    exact evalCell_nonneg_of_cellNonneg h hw0 hw1 hw2 hw3 hu0 hu1
  | splitC l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hu : u ≤ 1 / 2
    · have h1 := ihl h.1 (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (u := 2 * u)
        hw0 hw1 hw2 hw3 (by linarith) (by linarith)
      rw [evalCell_splitCLeft] at h1
      linarith
    · have h2 := ihr h.2 (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (u := 2 * u - 1)
        hw0 hw1 hw2 hw3 (by linarith) (by linarith)
      rw [evalCell_splitCRight] at h2
      linarith
  | splitE e l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at h
    cases e with
    | e01 =>
      by_cases hcmp : w0 ≤ w1
      · have h1 := ihl h.1 (w0 := 2 * w0) (w1 := w1 - w0) (w2 := w2) (w3 := w3) (u := u)
          (by linarith) (by linarith) hw2 hw3 hu0 hu1
        rw [splitEdgeLeft, evalCell_replaceHalf_01] at h1; linarith
      · have h2 := ihr h.2 (w0 := w0 - w1) (w1 := 2 * w1) (w2 := w2) (w3 := w3) (u := u)
          (by linarith) (by linarith) hw2 hw3 hu0 hu1
        rw [splitEdgeRight, evalCell_replaceHalf_10] at h2; linarith
    | e02 =>
      by_cases hcmp : w0 ≤ w2
      · have h1 := ihl h.1 (w0 := 2 * w0) (w1 := w1) (w2 := w2 - w0) (w3 := w3) (u := u)
          (by linarith) hw1 (by linarith) hw3 hu0 hu1
        rw [splitEdgeLeft, evalCell_replaceHalf_02] at h1; linarith
      · have h2 := ihr h.2 (w0 := w0 - w2) (w1 := w1) (w2 := 2 * w2) (w3 := w3) (u := u)
          (by linarith) hw1 (by linarith) hw3 hu0 hu1
        rw [splitEdgeRight, evalCell_replaceHalf_20] at h2; linarith
    | e03 =>
      by_cases hcmp : w0 ≤ w3
      · have h1 := ihl h.1 (w0 := 2 * w0) (w1 := w1) (w2 := w2) (w3 := w3 - w0) (u := u)
          (by linarith) hw1 hw2 (by linarith) hu0 hu1
        rw [splitEdgeLeft, evalCell_replaceHalf_03] at h1; linarith
      · have h2 := ihr h.2 (w0 := w0 - w3) (w1 := w1) (w2 := w2) (w3 := 2 * w3) (u := u)
          (by linarith) hw1 hw2 (by linarith) hu0 hu1
        rw [splitEdgeRight, evalCell_replaceHalf_30] at h2; linarith
    | e12 =>
      by_cases hcmp : w1 ≤ w2
      · have h1 := ihl h.1 (w0 := w0) (w1 := 2 * w1) (w2 := w2 - w1) (w3 := w3) (u := u)
          hw0 (by linarith) (by linarith) hw3 hu0 hu1
        rw [splitEdgeLeft, evalCell_replaceHalf_12] at h1; linarith
      · have h2 := ihr h.2 (w0 := w0) (w1 := w1 - w2) (w2 := 2 * w2) (w3 := w3) (u := u)
          hw0 (by linarith) (by linarith) hw3 hu0 hu1
        rw [splitEdgeRight, evalCell_replaceHalf_21] at h2; linarith
    | e13 =>
      by_cases hcmp : w1 ≤ w3
      · have h1 := ihl h.1 (w0 := w0) (w1 := 2 * w1) (w2 := w2) (w3 := w3 - w1) (u := u)
          hw0 (by linarith) hw2 (by linarith) hu0 hu1
        rw [splitEdgeLeft, evalCell_replaceHalf_13] at h1; linarith
      · have h2 := ihr h.2 (w0 := w0) (w1 := w1 - w3) (w2 := w2) (w3 := 2 * w3) (u := u)
          hw0 (by linarith) hw2 (by linarith) hu0 hu1
        rw [splitEdgeRight, evalCell_replaceHalf_31] at h2; linarith
    | e23 =>
      by_cases hcmp : w2 ≤ w3
      · have h1 := ihl h.1 (w0 := w0) (w1 := w1) (w2 := 2 * w2) (w3 := w3 - w2) (u := u)
          hw0 hw1 (by linarith) (by linarith) hu0 hu1
        rw [splitEdgeLeft, evalCell_replaceHalf_23] at h1; linarith
      · have h2 := ihr h.2 (w0 := w0) (w1 := w1) (w2 := w2 - w3) (w3 := 2 * w3) (u := u)
          hw0 hw1 (by linarith) (by linarith) hu0 hu1
        rw [splitEdgeRight, evalCell_replaceHalf_32] at h2; linarith

/-! ### Exact initial integer cells and 172-leaf subdivision trees -/

private def initFace00 : Cell (TripleCoeffs Int) where
  c000 := ⟨192, 360, 675⟩
  c001 := ⟨0, 84, 315⟩
  c002 := ⟨0, 84, 315⟩
  c003 := ⟨-128, -100, 75⟩
  c011 := ⟨192, 248, 451⟩
  c012 := ⟨0, 0, 147⟩
  c013 := ⟨128, 128, 275⟩
  c022 := ⟨192, 248, 451⟩
  c023 := ⟨128, 128, 275⟩
  c033 := ⟨64, 8, 99⟩
  c111 := ⟨768, 852, 1083⟩
  c112 := ⟨-128, -156, -37⟩
  c113 := ⟨256, 284, 459⟩
  c122 := ⟨-128, -156, -37⟩
  c123 := ⟨64, 36, 155⟩
  c133 := ⟨256, 228, 347⟩
  c222 := ⟨768, 852, 1083⟩
  c223 := ⟨256, 284, 459⟩
  c233 := ⟨256, 228, 347⟩
  c333 := ⟨768, 684, 747⟩

private def initFace01a : Cell (TripleCoeffs Int) where
  c000 := ⟨7392, 21, 0⟩
  c001 := ⟨640, -3147, 416⟩
  c002 := ⟨-5376, -6363, 0⟩
  c003 := ⟨640, -3147, 416⟩
  c011 := ⟨9760, 7030, 11650⟩
  c012 := ⟨6720, 6790, 14210⟩
  c013 := ⟨160, 230, 7650⟩
  c022 := ⟨4960, 7830, 18050⟩
  c023 := ⟨6720, 6790, 14210⟩
  c033 := ⟨9760, 7030, 11650⟩
  c111 := ⟨38400, 34200, 37350⟩
  c112 := ⟨12800, 11400, 17350⟩
  c113 := ⟨-6400, -5000, 3750⟩
  c122 := ⟨12800, 14200, 22950⟩
  c123 := ⟨3200, 4600, 13350⟩
  c133 := ⟨-6400, -5000, 3750⟩
  c222 := ⟨38400, 42600, 54150⟩
  c223 := ⟨12800, 14200, 22950⟩
  c233 := ⟨12800, 11400, 17350⟩
  c333 := ⟨38400, 34200, 37350⟩

private def initFace01b : Cell (TripleCoeffs Int) where
  c000 := ⟨9600, 1200, 150⟩
  c001 := ⟨0, -4200, -1050⟩
  c002 := ⟨8800, 750, 50⟩
  c003 := ⟨0, -4200, -1050⟩
  c011 := ⟨9600, 6800, 11350⟩
  c012 := ⟨320, -3670, -310⟩
  c013 := ⟨0, 0, 7350⟩
  c022 := ⟨8064, 357, 0⟩
  c023 := ⟨320, -3670, -310⟩
  c033 := ⟨9600, 6800, 11350⟩
  c111 := ⟨38400, 34200, 37350⟩
  c112 := ⟨9760, 7030, 11650⟩
  c113 := ⟨-6400, -5000, 3750⟩
  c122 := ⟨640, -3147, 416⟩
  c123 := ⟨160, 230, 7650⟩
  c133 := ⟨-6400, -5000, 3750⟩
  c222 := ⟨7392, 21, 0⟩
  c223 := ⟨640, -3147, 416⟩
  c233 := ⟨9760, 7030, 11650⟩
  c333 := ⟨38400, 34200, 37350⟩

private def initFace22 : Cell (TripleCoeffs Int) where
  c000 := ⟨768, 684, 747⟩
  c001 := ⟨256, 228, 347⟩
  c002 := ⟨256, 228, 347⟩
  c003 := ⟨-128, -100, 75⟩
  c011 := ⟨256, 284, 459⟩
  c012 := ⟨64, 36, 155⟩
  c013 := ⟨64, 92, 267⟩
  c022 := ⟨256, 284, 459⟩
  c023 := ⟨64, 92, 267⟩
  c033 := ⟨-128, -100, 75⟩
  c111 := ⟨768, 852, 1083⟩
  c112 := ⟨-128, -156, -37⟩
  c113 := ⟨256, 284, 459⟩
  c122 := ⟨-128, -156, -37⟩
  c123 := ⟨64, 36, 155⟩
  c133 := ⟨256, 228, 347⟩
  c222 := ⟨768, 852, 1083⟩
  c223 := ⟨256, 284, 459⟩
  c233 := ⟨256, 228, 347⟩
  c333 := ⟨768, 684, 747⟩

private def treeFace00 : CertTree :=
  (.splitE .e12 (.splitE .e03 .leaf .leaf) (.splitE .e03 .leaf .leaf))

private def treeFace01a : CertTree :=
  (.splitE .e13 (.splitE .e02 .leaf (.splitE .e02 (.splitC .leaf .leaf) (.splitE .e01 (.splitC .leaf .leaf) (.splitC (.splitE .e03 .leaf (.splitE .e02 .leaf .leaf)) (.splitE .e03 .leaf (.splitE .e02 (.splitC .leaf .leaf) (.splitE .e01 (.splitC .leaf .leaf) (.splitC (.splitE .e03 .leaf (.splitE .e02 .leaf .leaf)) (.splitE .e03 .leaf (.splitE .e02 (.splitC .leaf .leaf) (.splitC (.splitE .e02 .leaf .leaf) (.splitE .e02 (.splitC .leaf .leaf) (.splitC (.splitE .e01 .leaf (.splitE .e03 .leaf (.splitE .e02 .leaf .leaf))) (.splitE .e02 (.splitC .leaf .leaf) (.splitC .leaf (.splitC (.splitE .e02 .leaf .leaf) (.splitE .e02 .leaf (.splitC (.splitE .e02 .leaf .leaf) (.splitE .e02 .leaf (.splitE .e02 .leaf .leaf)))))))))))))))))))) (.splitE .e02 .leaf (.splitE .e02 (.splitC .leaf .leaf) (.splitE .e01 (.splitC .leaf .leaf) (.splitC (.splitE .e03 .leaf (.splitE .e02 .leaf .leaf)) (.splitE .e03 .leaf (.splitE .e02 (.splitC .leaf .leaf) (.splitE .e01 (.splitC .leaf .leaf) (.splitC (.splitE .e03 .leaf (.splitE .e02 .leaf .leaf)) (.splitE .e03 .leaf (.splitE .e02 (.splitC .leaf .leaf) (.splitC (.splitE .e02 .leaf .leaf) (.splitE .e02 (.splitC .leaf .leaf) (.splitC (.splitE .e01 .leaf (.splitE .e03 .leaf (.splitE .e02 .leaf .leaf))) (.splitE .e02 (.splitC .leaf .leaf) (.splitC .leaf (.splitC (.splitE .e02 .leaf .leaf) (.splitE .e02 .leaf (.splitC (.splitE .e02 .leaf .leaf) (.splitE .e02 .leaf (.splitE .e02 .leaf .leaf)))))))))))))))))))))

private def treeFace01b : CertTree :=
  (.splitE .e13 (.splitE .e01 (.splitE .e12 (.splitC (.splitE .e23 .leaf .leaf) (.splitE .e23 .leaf (.splitE .e12 (.splitE .e23 .leaf (.splitC (.splitE .e02 .leaf .leaf) (.splitE .e02 (.splitC .leaf (.splitC (.splitE .e12 (.splitE .e23 .leaf .leaf) .leaf) .leaf)) .leaf))) .leaf))) .leaf) (.splitC (.splitE .e03 (.splitE .e23 .leaf .leaf) .leaf) (.splitE .e03 (.splitE .e23 .leaf (.splitE .e23 .leaf (.splitE .e02 (.splitC (.splitE .e12 .leaf .leaf) (.splitE .e12 (.splitC .leaf (.splitE .e23 .leaf (.splitE .e23 .leaf .leaf))) .leaf)) .leaf))) (.splitE .e01 (.splitE .e12 (.splitC (.splitE .e23 .leaf .leaf) (.splitE .e23 .leaf (.splitC .leaf .leaf))) .leaf) (.splitC (.splitE .e03 (.splitE .e23 .leaf .leaf) .leaf) (.splitE .e03 (.splitE .e23 .leaf (.splitC .leaf .leaf)) (.splitE .e01 (.splitC .leaf .leaf) (.splitE .e03 (.splitC .leaf .leaf) .leaf)))))))) (.splitE .e01 (.splitE .e12 (.splitC (.splitE .e23 .leaf .leaf) (.splitE .e23 .leaf (.splitE .e12 (.splitE .e23 .leaf (.splitC (.splitE .e02 .leaf .leaf) (.splitE .e02 (.splitC .leaf (.splitC (.splitE .e12 (.splitE .e23 .leaf .leaf) .leaf) .leaf)) .leaf))) .leaf))) .leaf) (.splitC (.splitE .e03 (.splitE .e23 .leaf .leaf) .leaf) (.splitE .e03 (.splitE .e23 .leaf (.splitE .e23 .leaf (.splitE .e02 (.splitC (.splitE .e12 .leaf .leaf) (.splitE .e12 (.splitC .leaf (.splitE .e23 .leaf (.splitE .e23 .leaf .leaf))) .leaf)) .leaf))) (.splitE .e01 (.splitE .e12 (.splitC (.splitE .e23 .leaf .leaf) (.splitE .e23 .leaf (.splitC .leaf .leaf))) .leaf) (.splitC (.splitE .e03 (.splitE .e23 .leaf .leaf) .leaf) (.splitE .e03 (.splitE .e23 .leaf (.splitC .leaf .leaf)) (.splitE .e01 (.splitC .leaf .leaf) (.splitE .e03 (.splitC .leaf .leaf) .leaf)))))))))

private def treeFace22 : CertTree :=
  (.splitE .e12 (.splitE .e03 .leaf .leaf) (.splitE .e03 .leaf .leaf))

/-! ### Kernel verification of all 172 leaves (10,320 nonnegative coefficients, no `native_decide`) -/

private theorem cert_face00_ok : checkTree initFace00 treeFace00 = true := by decide

private theorem cert_face01a_ok : checkTree initFace01a treeFace01a = true := by decide

private theorem cert_face01b_ok : checkTree initFace01b treeFace01b = true := by decide

private theorem cert_face22_ok : checkTree initFace22 treeFace22 = true := by decide

/-! ### Exact polynomial identities linking initial cells to `endpointPoly` on the three faces -/


/-- On the face `a_{0,0} = 0` (convex hull of `(1,0,2), (1,2,0), (2,0,1), (2,1,0)`),
`endpointPoly` is nonnegative for all `c ∈ [0, 7/8]`. -/
public theorem endpointPoly_nonneg_face00 {w0 w1 w2 w3 c : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w0 + w1 + w2 + w3 = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 7 / 8) :
    0 ≤ endpointPoly
      (w1 + w2 + w3)
      (-w1 + w2 + w3)
      (w1 - w2 + w3)
      (-w0 - (1 / 2 : ℝ) * w1 - (1 / 2 : ℝ) * w2 + (1 / 2 : ℝ) * w3) c := by
  set u : ℝ := (8 / 7 : ℝ) * c
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hc_eq : c = (7 / 8 : ℝ) * u := by dsimp only [u]; ring
  have hcell : 0 ≤ evalCell initFace00 w0 w1 w2 w3 u :=
    evalCell_nonneg_of_checkTree cert_face00_ok hw0 hw1 hw2 hw3 hu0 hu1
  have hid : 48 * endpointPoly
      (w1 + w2 + w3)
      (-w1 + w2 + w3)
      (w1 - w2 + w3)
      (-w0 - (1 / 2 : ℝ) * w1 - (1 / 2 : ℝ) * w2 + (1 / 2 : ℝ) * w3) ((7 / 8 : ℝ) * u) =
      evalCell initFace00 w0 w1 w2 w3 u := by
    have hw3' : w3 = 1 - w0 - w1 - w2 := by linarith
    subst hw3'
    unfold endpointPoly edgeQuad edgeCubic evalCell evalTetra mapCell initFace00 evalTriple
    norm_num
    ring
  rw [hc_eq]
  linarith

/-- On the face `a_{0,1} = 0` (convex hull of `(0,1,2), (0,2,1), (2,0,1), (2,1,0)`),
`endpointPoly` is nonnegative for all `c ∈ [0, 7/8]`. -/
public theorem endpointPoly_nonneg_face01 {w0 w1 w2 w3 c : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w0 + w1 + w2 + w3 = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 7 / 8) :
    0 ≤ endpointPoly
      (w1 + w2 + w3)
      (-w1 + w2 + w3)
      (-w1 - w2 + w3)
      (w0 + (1 / 2 : ℝ) * w1 - (1 / 2 : ℝ) * w2 + (1 / 2 : ℝ) * w3) c := by
  set u : ℝ := (8 / 7 : ℝ) * c
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hc_eq : c = (7 / 8 : ℝ) * u := by dsimp only [u]; ring
  rw [hc_eq]
  by_cases hcmp : w0 ≤ 19 * w2
  · set a0 : ℝ := (20 / 19 : ℝ) * w0
    set a2 : ℝ := w2 - (1 / 19 : ℝ) * w0
    have ha0 : 0 ≤ a0 := by dsimp only [a0]; linarith
    have ha2 : 0 ≤ a2 := by dsimp only [a2]; linarith
    have hcell : 0 ≤ evalCell initFace01a a0 w1 a2 w3 u :=
      evalCell_nonneg_of_checkTree cert_face01a_ok ha0 hw1 ha2 hw3 hu0 hu1
    have hid : 2400 * endpointPoly
        (w1 + w2 + w3)
        (-w1 + w2 + w3)
        (-w1 - w2 + w3)
        (w0 + (1 / 2 : ℝ) * w1 - (1 / 2 : ℝ) * w2 + (1 / 2 : ℝ) * w3) ((7 / 8 : ℝ) * u) =
        evalCell initFace01a a0 w1 a2 w3 u := by
      have hw3' : w3 = 1 - w0 - w1 - w2 := by linarith
      dsimp only [a0, a2]
      subst hw3'
      unfold endpointPoly edgeQuad edgeCubic evalCell evalTetra mapCell initFace01a evalTriple
      norm_num
      ring
    linarith
  · set b0 : ℝ := w0 - 19 * w2
    set b2 : ℝ := 20 * w2
    have hb0 : 0 ≤ b0 := by dsimp only [b0]; linarith
    have hb2 : 0 ≤ b2 := by dsimp only [b2]; linarith
    have hcell : 0 ≤ evalCell initFace01b b0 w1 b2 w3 u :=
      evalCell_nonneg_of_checkTree cert_face01b_ok hb0 hw1 hb2 hw3 hu0 hu1
    have hid : 2400 * endpointPoly
        (w1 + w2 + w3)
        (-w1 + w2 + w3)
        (-w1 - w2 + w3)
        (w0 + (1 / 2 : ℝ) * w1 - (1 / 2 : ℝ) * w2 + (1 / 2 : ℝ) * w3) ((7 / 8 : ℝ) * u) =
        evalCell initFace01b b0 w1 b2 w3 u := by
      have hw3' : w3 = 1 - w0 - w1 - w2 := by linarith
      dsimp only [b0, b2]
      subst hw3'
      unfold endpointPoly edgeQuad edgeCubic evalCell evalTetra mapCell initFace01b evalTriple
      norm_num
      ring
    linarith

/-- On the face `a_{2,2} = 0` (convex hull of `(0,2,1), (1,2,0), (2,0,1), (2,1,0)`),
`endpointPoly` is nonnegative for all `c ∈ [0, 7/8]`. -/
public theorem endpointPoly_nonneg_face22 {w0 w1 w2 w3 c : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w0 + w1 + w2 + w3 = 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 7 / 8) :
    0 ≤ endpointPoly
      (w0 + w1 + w2 + w3)
      (-w0 - w1 + w2 + w3)
      (-w0 + w1 - w2 + w3)
      ((1 / 2 : ℝ) * w0 - (1 / 2 : ℝ) * w1 - (1 / 2 : ℝ) * w2 + (1 / 2 : ℝ) * w3) c := by
  set u : ℝ := (8 / 7 : ℝ) * c
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hc_eq : c = (7 / 8 : ℝ) * u := by dsimp only [u]; ring
  have hcell : 0 ≤ evalCell initFace22 w0 w1 w2 w3 u :=
    evalCell_nonneg_of_checkTree cert_face22_ok hw0 hw1 hw2 hw3 hu0 hu1
  have hid : 48 * endpointPoly
      (w0 + w1 + w2 + w3)
      (-w0 - w1 + w2 + w3)
      (-w0 + w1 - w2 + w3)
      ((1 / 2 : ℝ) * w0 - (1 / 2 : ℝ) * w1 - (1 / 2 : ℝ) * w2 + (1 / 2 : ℝ) * w3) ((7 / 8 : ℝ) * u) =
      evalCell initFace22 w0 w1 w2 w3 u := by
    have hw3' : w3 = 1 - w0 - w1 - w2 := by linarith
    subst hw3'
    unfold endpointPoly edgeQuad edgeCubic evalCell evalTetra mapCell initFace22 evalTriple
    norm_num
    ring
  rw [hc_eq]
  linarith

end PermanentalStars

