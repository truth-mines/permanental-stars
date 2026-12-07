module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Topology.Connected.Basic

/-!
# Permanental Stars: Direct-Sum Disproof, Transposition-Edge Classification, and Permutation Isolation

A doubly stochastic matrix `B ∈ Ω_n = doublyStochastic ℝ (Fin n)` is a **permanental star**
(`IsPermanentalStar B`) if `per((1 - t) B + t A) ≤ (1 - t) per(B) + t per(A)` for all `A ∈ Ω_n`
and all `t ∈ [0, 1]`.

1. `directSum_disproof`: every matrix in `Ω_1` and `Ω_2` is a star; `I_m` is a star in every
   order `m`; and for every `n ≥ 3`, `S(19/20) ∈ Ω_2` and `I_{n-2} ∈ Ω_{n-2}` are stars whose
   direct sum fails against `cycleEdge (1/25) ⊕ I_{n-3}` at `t = 1/2` with exact excess
   `1/200000`.
2. `centralBlock_isPermanentalStar`: `J_2 ⊕ [1] = transpositionEdge (1/2)` is a non-permutation
   star in `Ω_3`.
3. `transpositionEdge_classification`: for `x ∈ [0, 1]`, `S(x) ⊕ [1]` is a star if and only if
   `x ∈ {0, 1} ∪ [1/16, 15/16]`; in particular `starSet 3` is not convex.
4. `topological_isolation`: for every `n ≥ 3`, every permutation matrix is an isolated point of
   `starSet n`, so `starSet n` is neither preconnected nor connected and is not star-shaped about
   any of its points.

**Attribution and scope**: Wang (*Amer. Math. Monthly* 86 (1979), 119–121) conjectured that only
permutation matrices are stars for `n ≥ 3`. Karuppan Chetty & Maria Arulraj (*Linear Algebra Appl.*
277 (1998), 49–56) refuted Wang's conjecture, claimed Theorem 2.1 (`S(x) ⊕ [1]` is a star for all
`x ∈ [0, 1]`), and posed Conjecture 4.1 (direct-sum closure) and Conjecture 4.2 (a necessary block
form). Cheon & Wanless (*Linear Algebra Appl.* 403 (2005), 314–342, Conjecture 29′) stated the
block characterization as an equivalence; Divya & Somasundaram (*J. Anal. Appl.* 20 (2022), 69–80)
listed direct-sum closure as open for `n ≥ 4`. Here `directSum_disproof` refutes Theorem 2.1,
Conjecture 4.1, and the sufficiency direction of Conjecture 29′, and `centralBlock_isPermanentalStar`
independently recovers the disproof of Wang (1979). **Necessity of the block form in Conjecture 4.2
/ Conjecture 29′ is not tested here.**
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

section HeadlineTheorems

/-- **Direct-sum disproof and minimality**: every matrix in `Ω_1` and `Ω_2` is a star; `I_m` is a
star in every order `m`; and for every `n ≥ 3`, direct-sum closure fails with an explicit order-3
midpoint excess `1/200000` (refuting Karuppan Chetty & Maria Arulraj 1998 Theorem 2.1 and
Conjecture 4.1, and Cheon & Wanless 2005 Conjecture 29′ sufficiency). -/
theorem directSum_disproof :
    (∀ B : Matrix (Fin 1) (Fin 1) ℝ, B ∈ doublyStochastic ℝ (Fin 1) → IsPermanentalStar B) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℝ, B ∈ doublyStochastic ℝ (Fin 2) → IsPermanentalStar B) ∧
    (∀ m : ℕ, IsPermanentalStar (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
    (∀ n : ℕ, (hn : 3 ≤ n) →
      ∃ (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ),
        IsPermanentalStar B₁ ∧ IsPermanentalStar B₂ ∧
        ¬ IsPermanentalStar
          ((blockDiag B₁ B₂).reindex
            (finCongr (Nat.add_sub_of_le (Nat.le_of_succ_le hn)))
            (finCongr (Nat.add_sub_of_le (Nat.le_of_succ_le hn))))) ∧
    (¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, IsPermanentalStar (transpositionEdge x)) ∧
    (transpositionEdge (19 / 20) ∈ doublyStochastic ℝ (Fin 3) ∧
     cycleEdge (1 / 25) ∈ doublyStochastic ℝ (Fin 3) ∧
     ((1 / 2 : ℝ) • transpositionEdge (19 / 20) + (1 / 2 : ℝ) • cycleEdge (1 / 25)).permanent -
       ((1 / 2 : ℝ) * (transpositionEdge (19 / 20)).permanent +
        (1 / 2 : ℝ) * (cycleEdge (1 / 25)).permanent) = 1 / 200000) := by
  sorry

/-- **Central block star theorem** (independent self-contained recovery of the disproof of Wang's
1979 conjecture): `J_2 ⊕ [1] = transpositionEdge (1/2)` is a non-permutation star in `Ω_3`. -/
theorem centralBlock_isPermanentalStar :
    IsPermanentalStar (transpositionEdge (1 / 2)) ∧
    ¬ ∃ σ : Equiv.Perm (Fin 3), transpositionEdge (1 / 2) = σ.permMatrix ℝ := by
  sorry

/-- **Sharp `Ω_3` transposition-edge classification**: for `x ∈ [0, 1]`, `S(x) ⊕ [1]` is a
permanental star if and only if `x ∈ {0, 1} ∪ [1/16, 15/16]`. In particular, `starSet 3` is not
convex. -/
theorem transpositionEdge_classification :
    (∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      (IsPermanentalStar (transpositionEdge x) ↔
        x = 0 ∨ x = 1 ∨ x ∈ Set.Icc (1 / 16 : ℝ) (15 / 16))) ∧
    ¬ Convex ℝ (starSet 3) := by
  sorry

/-- **Topological isolation in every order `n ≥ 3`**: every permutation matrix `σ.permMatrix ℝ` is
an isolated point of `starSet n`, so `starSet n` is neither preconnected nor connected and is not
star-shaped about any of its points. -/
theorem topological_isolation :
    ∀ n : ℕ, 3 ≤ n →
      (∀ σ : Equiv.Perm (Fin n),
        IsPermanentalStar (σ.permMatrix ℝ) ∧
        ∃ U : Set (Matrix (Fin n) (Fin n) ℝ),
          IsOpen U ∧ σ.permMatrix ℝ ∈ U ∧ U ∩ starSet n = {σ.permMatrix ℝ}) ∧
      ¬ IsPreconnected (starSet n) ∧
      ¬ IsConnected (starSet n) ∧
      ¬ ∃ B ∈ starSet n, StarConvex ℝ B (starSet n) := by
  sorry

end HeadlineTheorems

end PermanentalStars
