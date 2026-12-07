module

public import PermanentalStars.ChallengeDefs
import PermanentalStars.Defs
import PermanentalStars.IdentityAndDirectSum
import PermanentalStars.CentralBlock
import PermanentalStars.BernsteinCert
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Sharp Classification of the `Ω_3` Transposition Edge

This module proves `transpositionEdge_classification`:
for `x ∈ [0, 1]`,
`IsPermanentalStar (transpositionEdge x) ↔ x = 0 ∨ x = 1 ∨ x ∈ [1/16, 15/16]`,
and deduces that `starSet 3` is not convex.

Proof outline:
1. By Birkhoff's theorem (`exists_eq_sum_perm_of_mem_doublyStochastic`), every matrix on one of the
   faces `A 0 0 = 0`, `A 0 1 = 0`, `A 2 2 = 0` is a convex combination of its four supported
   permutation matrices; `BernsteinCert` certifies `0 ≤ endpointPoly (coordV A) ... c` for
   `c ∈ [0, 7/8]`.
2. Simultaneous `(0, 1)` row-and-column exchange extends `0 ≤ endpointPoly` to `A 1 1 = 0` and
   `A 1 0 = 0`.
3. Extending any nonconstant feasible ray from `B = transpositionEdge ((1 + c)/2)` to the boundary
   of `Ω_3` hits one of those five faces, where both `edgeQuad ≥ 0` and `endpointPoly ≥ 0`, hence
   the cubic chord deficit is nonnegative along the whole segment.
4. Row-swap symmetry `x ↦ 1 - x` covers `[1/16, 15/16]`, while `IdentityAndDirectSum` provides
   the permutation endpoints `{0, 1}` and excludes `(0, 1/16) ∪ (15/16, 1)`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace PermanentalStars

/-! ### Birkhoff face decomposition and nonnegativity of `endpointPoly` on the five boundary faces -/

/-- Coordinates of any `A ∈ Ω_3` expressed in terms of its six Birkhoff permutation weights. -/
private lemma birkhoff_fin3_coords {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    ∃ w012 w021 w102 w120 w201 w210 : ℝ,
      0 ≤ w012 ∧ 0 ≤ w021 ∧ 0 ≤ w102 ∧ 0 ≤ w120 ∧ 0 ≤ w201 ∧ 0 ≤ w210 ∧
      w012 + w021 + w102 + w120 + w201 + w210 = 1 ∧
      A 0 0 = w012 + w021 ∧
      A 0 1 = w102 + w120 ∧
      A 2 2 = w012 + w102 ∧
      coordV A = w021 + w120 + w201 + w210 ∧
      coordR A = -w021 - w120 + w201 + w210 ∧
      coordS A = -w021 + w120 - w201 + w210 ∧
      coordH A = w012 + (1 / 2 : ℝ) * w021 - w102 - (1 / 2 : ℝ) * w120 -
        (1 / 2 : ℝ) * w201 + (1 / 2 : ℝ) * w210 := by
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  let p012 : Equiv.Perm (Fin 3) := 1
  let p021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p201 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let p210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {p012, p021, p102, p120, p201, p210} := by decide
  have h1 : p012 ∉ ({p021, p102, p120, p201, p210} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h2 : p021 ∉ ({p102, p120, p201, p210} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h3 : p102 ∉ ({p120, p201, p210} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h4 : p120 ∉ ({p201, p210} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h5 : p201 ∉ ({p210} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hsum_eq : ∀ f : Equiv.Perm (Fin 3) → ℝ,
      ∑ σ : Equiv.Perm (Fin 3), f σ =
        f p012 + f p021 + f p102 + f p120 + f p201 + f p210 := by
    intro f
    rw [huniv, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
    ring
  have hentry : ∀ i j : Fin 3,
      A i j =
        w p012 * (if p012 i = j then 1 else 0) +
        w p021 * (if p021 i = j then 1 else 0) +
        w p102 * (if p102 i = j then 1 else 0) +
        w p120 * (if p120 i = j then 1 else 0) +
        w p201 * (if p201 i = j then 1 else 0) +
        w p210 * (if p210 i = j then 1 else 0) := by
    intro i j
    have h := congrFun (congrFun hwM.symm i) j
    rw [Matrix.sum_apply] at h
    simp_rw [Matrix.smul_apply, smul_eq_mul, permMatrix_apply] at h
    rw [hsum_eq] at h
    exact h
  have e012 : p012 0 = 0 ∧ p012 1 = 1 ∧ p012 2 = 2 := by decide
  have e021 : p021 0 = 0 ∧ p021 1 = 2 ∧ p021 2 = 1 := by decide
  have e102 : p102 0 = 1 ∧ p102 1 = 0 ∧ p102 2 = 2 := by decide
  have e120 : p120 0 = 1 ∧ p120 1 = 2 ∧ p120 2 = 0 := by decide
  have e201 : p201 0 = 2 ∧ p201 1 = 0 ∧ p201 2 = 1 := by decide
  have e210 : p210 0 = 2 ∧ p210 1 = 1 ∧ p210 2 = 0 := by decide
  have hA00 : A 0 0 = w p012 + w p021 := by
    have := hentry 0 0; simp [e012.1, e021.1, e102.1, e120.1, e201.1, e210.1] at this; linarith
  have hA01 : A 0 1 = w p102 + w p120 := by
    have := hentry 0 1; simp [e012.1, e021.1, e102.1, e120.1, e201.1, e210.1] at this; linarith
  have hA02 : A 0 2 = w p201 + w p210 := by
    have := hentry 0 2; simp [e012.1, e021.1, e102.1, e120.1, e201.1, e210.1] at this; linarith
  have hA10 : A 1 0 = w p102 + w p201 := by
    have := hentry 1 0; simp [e012.2.1, e021.2.1, e102.2.1, e120.2.1, e201.2.1, e210.2.1] at this
    linarith
  have hA11 : A 1 1 = w p012 + w p210 := by
    have := hentry 1 1; simp [e012.2.1, e021.2.1, e102.2.1, e120.2.1, e201.2.1, e210.2.1] at this
    linarith
  have hA12 : A 1 2 = w p021 + w p120 := by
    have := hentry 1 2; simp [e012.2.1, e021.2.1, e102.2.1, e120.2.1, e201.2.1, e210.2.1] at this
    linarith
  have hA20 : A 2 0 = w p120 + w p210 := by
    have := hentry 2 0; simp [e012.2.2, e021.2.2, e102.2.2, e120.2.2, e201.2.2, e210.2.2] at this
    linarith
  have hA21 : A 2 1 = w p021 + w p201 := by
    have := hentry 2 1; simp [e012.2.2, e021.2.2, e102.2.2, e120.2.2, e201.2.2, e210.2.2] at this
    linarith
  have hA22 : A 2 2 = w p012 + w p102 := by
    have := hentry 2 2; simp [e012.2.2, e021.2.2, e102.2.2, e120.2.2, e201.2.2, e210.2.2] at this
    linarith
  have htot : w p012 + w p021 + w p102 + w p120 + w p201 + w p210 = 1 := by
    rw [← hsum_eq]; exact hw1
  refine ⟨w p012, w p021, w p102, w p120, w p201, w p210,
    hw0 _, hw0 _, hw0 _, hw0 _, hw0 _, hw0 _, htot, hA00, hA01, hA22, ?_, ?_, ?_, ?_⟩
  · unfold coordV; linarith
  · unfold coordR; linarith
  · unfold coordS; linarith
  · unfold coordH; linarith

/-- Nonnegativity of `endpointPoly` on the three base faces `A 0 0 = 0`, `A 0 1 = 0`, `A 2 2 = 0`. -/
private lemma endpointPoly_nonneg_three_faces {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) (hface : A 0 0 = 0 ∨ A 0 1 = 0 ∨ A 2 2 = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 7 / 8) :
    0 ≤ endpointPoly (coordV A) (coordR A) (coordS A) (coordH A) c := by
  obtain ⟨w012, w021, w102, w120, w201, w210,
    h012, h021, h102, h120, h201, h210, htot, hA00, hA01, hA22, hv, hr, hs, hh⟩ :=
    birkhoff_fin3_coords hA
  rcases hface with h00 | h01 | h22
  · have hw012 : w012 = 0 := by linarith
    have hw021 : w021 = 0 := by linarith
    rw [hv, hr, hs, hh, hw012, hw021]
    have hsum : w102 + w120 + w201 + w210 = 1 := by linarith
    convert endpointPoly_nonneg_face00 h102 h120 h201 h210 hsum hc0 hc1 using 2 <;> ring
  · have hw102 : w102 = 0 := by linarith
    have hw120 : w120 = 0 := by linarith
    rw [hv, hr, hs, hh, hw102, hw120]
    have hsum : w012 + w021 + w201 + w210 = 1 := by linarith
    convert endpointPoly_nonneg_face01 h012 h021 h201 h210 hsum hc0 hc1 using 2 <;> ring
  · have hw012 : w012 = 0 := by linarith
    have hw102 : w102 = 0 := by linarith
    rw [hv, hr, hs, hh, hw012, hw102]
    have hsum : w021 + w120 + w201 + w210 = 1 := by linarith
    convert endpointPoly_nonneg_face22 h021 h120 h201 h210 hsum hc0 hc1 using 2; ring

/-- Nonnegativity of `endpointPoly` on all five initially-positive boundary faces. -/
private lemma endpointPoly_nonneg_five_faces {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3))
    (hface : A 0 0 = 0 ∨ A 1 1 = 0 ∨ A 0 1 = 0 ∨ A 1 0 = 0 ∨ A 2 2 = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 7 / 8) :
    0 ≤ endpointPoly (coordV A) (coordR A) (coordS A) (coordH A) c := by
  rcases hface with h00 | h11 | h01 | h10 | h22
  · exact endpointPoly_nonneg_three_faces hA (Or.inl h00) hc0 hc1
  · -- Simultaneous swap of rows/columns 0 and 1 sends A 1 1 to A' 0 0
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let A' : Matrix (Fin 3) (Fin 3) ℝ := A.submatrix σ σ
    have hA' : A' ∈ doublyStochastic ℝ (Fin 3) := (submatrix_mem_doublyStochastic_iff σ σ).mpr hA
    have h0 : A' 0 0 = 0 := by
      have hs0 : σ 0 = 1 := by decide
      simpa [A', Matrix.submatrix_apply, hs0] using h11
    have hres := endpointPoly_nonneg_three_faces hA' (Or.inl h0) hc0 hc1
    have hs0 : σ 0 = 1 := by decide
    have hs1 : σ 1 = 0 := by decide
    have hs2 : σ 2 = 2 := by decide
    have heq : endpointPoly (coordV A') (coordR A') (coordS A') (coordH A') c =
        endpointPoly (coordV A) (coordR A) (coordS A) (coordH A) c := by
      unfold endpointPoly edgeQuad edgeCubic coordV coordR coordS coordH
      simp only [A', Matrix.submatrix_apply, hs0, hs1, hs2]
      ring
    linarith
  · exact endpointPoly_nonneg_three_faces hA (Or.inr (Or.inl h01)) hc0 hc1
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let A' : Matrix (Fin 3) (Fin 3) ℝ := A.submatrix σ σ
    have hA' : A' ∈ doublyStochastic ℝ (Fin 3) := (submatrix_mem_doublyStochastic_iff σ σ).mpr hA
    have h0 : A' 0 1 = 0 := by
      have hs0 : σ 0 = 1 := by decide
      have hs1 : σ 1 = 0 := by decide
      simpa [A', Matrix.submatrix_apply, hs0, hs1] using h10
    have hres := endpointPoly_nonneg_three_faces hA' (Or.inr (Or.inl h0)) hc0 hc1
    have hs0 : σ 0 = 1 := by decide
    have hs1 : σ 1 = 0 := by decide
    have hs2 : σ 2 = 2 := by decide
    have heq : endpointPoly (coordV A') (coordR A') (coordS A') (coordH A') c =
        endpointPoly (coordV A) (coordR A) (coordS A) (coordH A) c := by
      unfold endpointPoly edgeQuad edgeCubic coordV coordR coordS coordH
      simp only [A', Matrix.submatrix_apply, hs0, hs1, hs2]
      ring
    linarith
  · exact endpointPoly_nonneg_three_faces hA (Or.inr (Or.inr h22)) hc0 hc1

/-! ### Ray extension to the boundary and sufficiency on `[1/16, 15/16]` -/

/-- Extending a nonconstant ray from `B = transpositionEdge x` (`0 < x < 1`) through `A ∈ Ω_3`
reaches a boundary point `A' ∈ Ω_3` with a zero among `{00, 11, 01, 10, 22}`. -/
private lemma exists_boundary_ray_extension {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin 3))
    (hne : A ≠ transpositionEdge x) :
    ∃ (A' : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ),
      A' ∈ doublyStochastic ℝ (Fin 3) ∧
      (A' 0 0 = 0 ∨ A' 1 1 = 0 ∨ A' 0 1 = 0 ∨ A' 1 0 = 0 ∨ A' 2 2 = 0) ∧
      0 ≤ u ∧ u ≤ 1 ∧
      A = transpositionEdge x + u • (A' - transpositionEdge x) := by
  let B := transpositionEdge x
  let E : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (0, 1), (1, 0), (2, 2)}
  have hB_pos : ∀ p ∈ E, 0 < B p.1 p.2 := by
    intro p hp
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      simp [B, transpositionEdge_eq_of] <;> linarith
  have hB_zero : ∀ p : Fin 3 × Fin 3, p ∉ E → B p.1 p.2 = 0 := by
    rintro ⟨i, j⟩ hp
    fin_cases i <;> fin_cases j <;> simp [E] at hp <;> simp [B, transpositionEdge_eq_of]
  let S : Finset (Fin 3 × Fin 3) := E.filter fun p ↦ A p.1 p.2 < B p.1 p.2
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ i j : Fin 3, B i j ≤ A i j := by
      intro i j
      by_cases hmem : (i, j) ∈ E
      · by_contra hlt
        push Not at hlt
        have : (i, j) ∈ S := Finset.mem_filter.mpr ⟨hmem, hlt⟩
        rw [hemp] at this
        exact Finset.notMem_empty _ this
      · rw [hB_zero (i, j) hmem]
        exact nonneg_of_mem_doublyStochastic hA
    have hB_ds : B ∈ doublyStochastic ℝ (Fin 3) :=
      transpositionEdge_mem_doublyStochastic hx0.le hx1.le
    apply hne
    ext i j
    have hsum_eq : ∑ k : Fin 3, (A i k - B i k) = 0 := by
      rw [Finset.sum_sub_distrib, sum_row_of_mem_doublyStochastic hA i,
        sum_row_of_mem_doublyStochastic hB_ds i, sub_self]
    have hsub_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sub_nonneg.mpr (hle i k))).mp
      hsum_eq j (Finset.mem_univ j)
    linarith
  let ratio : Fin 3 × Fin 3 → ℝ := fun p ↦ B p.1 p.2 / (B p.1 p.2 - A p.1 p.2)
  obtain ⟨p₀, hp₀S, hp₀min⟩ := Finset.exists_min_image S ratio hS_ne
  set w : ℝ := ratio p₀
  have hp₀E : p₀ ∈ E := (Finset.mem_filter.mp hp₀S).1
  have hp₀lt : A p₀.1 p₀.2 < B p₀.1 p₀.2 := (Finset.mem_filter.mp hp₀S).2
  have hw_ge1 : 1 ≤ w := by
    dsimp only [w, ratio]
    rw [one_le_div (by linarith)]
    linarith [nonneg_of_mem_doublyStochastic hA (i := p₀.1) (j := p₀.2)]
  have hw_pos : 0 < w := by linarith
  let A' : Matrix (Fin 3) (Fin 3) ℝ := B + w • (A - B)
  have hB_ds : B ∈ doublyStochastic ℝ (Fin 3) :=
    transpositionEdge_mem_doublyStochastic hx0.le hx1.le
  have hA'_ds : A' ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [A', Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      by_cases hlt : A i j < B i j
      · have hmemE : (i, j) ∈ E := by
          by_contra hnot
          have h0 := hB_zero (i, j) hnot
          linarith [nonneg_of_mem_doublyStochastic hA (i := i) (j := j)]
        have hmemS : (i, j) ∈ S := Finset.mem_filter.mpr ⟨hmemE, hlt⟩
        have hle_r : w ≤ ratio (i, j) := hp₀min (i, j) hmemS
        dsimp only [ratio] at hle_r
        have hdiff_pos : 0 < B i j - A i j := by linarith
        have hmul := (le_div_iff₀ hdiff_pos).mp hle_r
        linarith
      · push Not at hlt
        have hBnn : 0 ≤ B i j := nonneg_of_mem_doublyStochastic hB_ds
        nlinarith only [hw_pos, hlt, hBnn]
    · simp only [A', Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_row_of_mem_doublyStochastic hA i, sum_row_of_mem_doublyStochastic hB_ds i]
      ring
    · simp only [A', Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_col_of_mem_doublyStochastic hA j, sum_col_of_mem_doublyStochastic hB_ds j]
      ring
  have hzero : A' p₀.1 p₀.2 = 0 := by
    simp only [A', Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, w, ratio]
    field_simp [(by linarith : B p₀.1 p₀.2 - A p₀.1 p₀.2 ≠ 0)]
    ring
  have hface : A' 0 0 = 0 ∨ A' 1 1 = 0 ∨ A' 0 1 = 0 ∨ A' 1 0 = 0 ∨ A' 2 2 = 0 := by
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp₀E
    rcases hp₀E with h | h | h | h | h
    · left; rw [h] at hzero; exact hzero
    · right; left; rw [h] at hzero; exact hzero
    · right; right; left; rw [h] at hzero; exact hzero
    · right; right; right; left; rw [h] at hzero; exact hzero
    · right; right; right; right; rw [h] at hzero; exact hzero
  refine ⟨A', 1 / w, hA'_ds, hface, by positivity, (div_le_one hw_pos).mpr hw_ge1, ?_⟩
  ext i j
  simp only [A', Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp [hw_pos.ne']
  ring

/-- For every `x ∈ [1/2, 15/16]`, `transpositionEdge x` is a permanental star in `Ω_3`. -/
private lemma transpositionEdge_star_of_mem_upper_half {x : ℝ}
    (hx_lo : 1 / 2 ≤ x) (hx_hi : x ≤ 15 / 16) :
    IsPermanentalStar (transpositionEdge x) := by
  refine ⟨transpositionEdge_mem_doublyStochastic (by linarith) (by linarith),
    fun A hA t ht0 ht1 ↦ ?_⟩
  by_cases hEq : A = transpositionEdge x
  · subst hEq
    have : (1 - t) • transpositionEdge x + t • transpositionEdge x = transpositionEdge x := by
      ext i j; simp; ring
    rw [this]; linarith
  · obtain ⟨A', u, hA'_ds, hface, hu0, hu1, hA_eq⟩ :=
      exists_boundary_ray_extension (by linarith) (by linarith) hA hEq
    set c : ℝ := 2 * x - 1
    have hx_eq : x = (1 + c) / 2 := by dsimp only [c]; ring
    have hc0 : 0 ≤ c := by dsimp only [c]; linarith
    have hc1 : c ≤ 7 / 8 := by dsimp only [c]; linarith
    have hdef := eight_mul_chord_deficit_on_ray hA'_ds c u t
    rw [← hx_eq, ← hA_eq] at hdef
    obtain ⟨hv0, _, hr, hs, _⟩ := doublyStochastic_fin3_coord_bounds hA'_ds
    set v := coordV A'
    set r := coordR A'
    set s := coordS A'
    set h := coordH A'
    have hQ : 0 ≤ edgeQuad v r s h c := by
      have hr2 : r ^ 2 ≤ v ^ 2 := by rw [← sq_abs r]; nlinarith [abs_nonneg r, hr]
      have hs2 : s ^ 2 ≤ v ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s, hs]
      have hrs : -(v ^ 2) ≤ r * s := by
        have h1 : |r * s| ≤ v ^ 2 := by
          rw [abs_mul]
          have := mul_le_mul hr hs (abs_nonneg s) hv0
          nlinarith
        linarith [neg_abs_le (r * s)]
      have hdecomp : edgeQuad v r s h c =
          4 * (h - c - c * v) ^ 2 + (7 - 4 * c - 4 * c ^ 2) * v ^ 2 +
            (v ^ 2 - r ^ 2) + (v ^ 2 - s ^ 2) + 4 * c * (r * s + v ^ 2) := by
        unfold edgeQuad; ring
      rw [hdecomp]
      have hpoly : 0 ≤ 7 - 4 * c - 4 * c ^ 2 := by nlinarith only [hc0, hc1]
      nlinarith only [sq_nonneg (h - c - c * v), sq_nonneg v, hpoly, hr2, hs2, hrs, hc0]
    have hH : 0 ≤ endpointPoly v r s h c :=
      endpointPoly_nonneg_five_faces hA'_ds hface hc0 hc1
    have hbrack : 0 ≤ edgeQuad v r s h c + u * (1 + t) * edgeCubic v r s h c := by
      have hconv : edgeQuad v r s h c + u * (1 + t) * edgeCubic v r s h c =
          (1 - u * (1 + t) / 2) * edgeQuad v r s h c +
            (u * (1 + t) / 2) * endpointPoly v r s h c := by
        unfold endpointPoly; ring
      rw [hconv]
      have hu1t_nn : 0 ≤ u * (1 + t) / 2 := by nlinarith only [hu0, ht0]
      have hu1t_le : u * (1 + t) / 2 ≤ 1 := by nlinarith only [hu0, hu1, ht0, ht1]
      nlinarith only [hQ, hH, hu1t_nn, hu1t_le]
    have hprod : 0 ≤ u ^ 2 * t * (1 - t) *
        (edgeQuad v r s h c + u * (1 + t) * edgeCubic v r s h c) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg u) ht0) (by linarith)) hbrack
    linarith

/-- **Main Theorem (Sharp `Ω_3` Transposition-Edge Classification)**:
`transpositionEdge x` is a permanental star if and only if `x ∈ {0, 1} ∪ [1/16, 15/16]`,
and consequently `starSet 3` is nonconvex. -/
public theorem transpositionEdge_classification :
    (∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      (IsPermanentalStar (transpositionEdge x) ↔
        x = 0 ∨ x = 1 ∨ x ∈ Set.Icc (1 / 16 : ℝ) (15 / 16))) ∧
    ¬ Convex ℝ (starSet 3) := by
  have hclass : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      (IsPermanentalStar (transpositionEdge x) ↔
        x = 0 ∨ x = 1 ∨ x ∈ Set.Icc (1 / 16 : ℝ) (15 / 16)) := by
    intro x ⟨hx0, hx1⟩
    constructor
    · intro hstar
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hne0, hne1, hnot_mid⟩
      have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne0)
      have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hne1
      have houter : (0 < x ∧ x < 1 / 16) ∨ (15 / 16 < x ∧ x < 1) := by
        by_cases h16 : x < 1 / 16
        · exact Or.inl ⟨hx_pos, h16⟩
        · push Not at h16
          have h15 : 15 / 16 < x := by
            by_contra hle; exact hnot_mid ⟨h16, not_lt.mp hle⟩
          exact Or.inr ⟨h15, hx_lt1⟩
      exact transpositionEdge_not_star_of_outer houter hstar
    · rintro (rfl | rfl | ⟨hlo, hhi⟩)
      · have h0 : transpositionEdge 0 = (Equiv.swap (0 : Fin 3) 1).permMatrix ℝ := by
          rw [transpositionEdge_eq_of]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
        rw [h0]
        exact isPermanentalStar_permMatrix _
      · have h1 : transpositionEdge 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          rw [transpositionEdge_eq_of]
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        rw [h1]
        exact isPermanentalStar_one
      · by_cases hhalf : 1 / 2 ≤ x
        · exact transpositionEdge_star_of_mem_upper_half hhalf hhi
        · push Not at hhalf
          rw [← isPermanentalStar_transpositionEdge_one_sub x]
          exact transpositionEdge_star_of_mem_upper_half (by linarith) (by linarith)
  refine ⟨hclass, ?_⟩
  intro hconv
  have h1 : transpositionEdge 1 ∈ starSet 3 :=
    (hclass 1 ⟨by norm_num, by norm_num⟩).mpr (Or.inr (Or.inl rfl))
  have hhalf : transpositionEdge (1 / 2) ∈ starSet 3 :=
    (hclass (1 / 2) ⟨by norm_num, by norm_num⟩).mpr (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
  have hmid : (9 / 10 : ℝ) • transpositionEdge 1 + (1 / 10 : ℝ) • transpositionEdge (1 / 2) ∈
      starSet 3 := hconv h1 hhalf (by norm_num) (by norm_num) (by norm_num)
  have heq : (9 / 10 : ℝ) • transpositionEdge 1 + (1 / 10 : ℝ) • transpositionEdge (1 / 2) =
      transpositionEdge (19 / 20) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [transpositionEdge_eq_of, transpositionEdge_eq_of, transpositionEdge_eq_of]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [heq] at hmid
  exact transpositionEdge_not_star_of_outer (Or.inr ⟨by norm_num, by norm_num⟩) hmid

end PermanentalStars
