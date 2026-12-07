module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Topology.Connected.Basic

/-!
# Shared Core Definitions for Permanental Stars

Minimal Mathlib-only definitions referenced by the four headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace PermanentalStars

/-- A doubly stochastic matrix `B ∈ Ω_n` is a **permanental star** if the permanent is convex
along every chord from `B` to any `A ∈ Ω_n`, i.e.,
`per((1 - t) B + t A) ≤ (1 - t) per(B) + t per(A)` for all `t ∈ [0, 1]`. -/
def IsPermanentalStar {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  B ∈ doublyStochastic ℝ (Fin n) ∧
  ∀ A ∈ doublyStochastic ℝ (Fin n), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ((1 - t) • B + t • A).permanent ≤ (1 - t) * B.permanent + t * A.permanent

/-- The set of all permanental stars of order `n`. -/
def starSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {B | IsPermanentalStar B}

/-- The block direct sum `A ⊕ B` of matrices of orders `m` and `k`, indexed by `Fin (m + k)`. -/
def blockDiag {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (m + k)) (Fin (m + k)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv

/-- The doubly stochastic `2 × 2` matrix `S(x)` with diagonal `x` and off-diagonal `1 - x`. -/
def twoByTwoEdge (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![x, 1 - x], ![1 - x, x]]

/-- The transposition-edge matrix `S(x) ⊕ [1]` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def transpositionEdge (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  blockDiag (twoByTwoEdge x) (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- The three-cycle edge matrix `A_a = (1 - a) I_3 + a C` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def cycleEdge (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 - a, a, 0], ![0, 1 - a, a], ![a, 0, 1 - a]]

end PermanentalStars
