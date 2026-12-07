module

public import PermanentalStars.ChallengeDefs
import PermanentalStars.Defs

/-!
# Self-Contained Proof That the Central Block `J_2 ⊕ [1]` Is a Permanental Star

This module proves `centralBlock_isPermanentalStar`, giving a self-contained proof that
`J_2 ⊕ [1] = transpositionEdge (1/2)` is a permanental star in `Ω_3` and is not a permutation
matrix (independently recovering the disproof of Wang's 1979 conjecture).

It also exports the affine coordinate system `(coordV, coordR, coordS, coordH)` on `Ω_3` and the
general transposition-edge permanent expansion `eight_mul_permanent_transpositionEdge_chord`, which
are reused in `EdgeClassification.lean`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace PermanentalStars

/-! ### Affine coordinates on `Ω_3` -/

/-- Coordinate `v = 1 - A_{2,2}` on `Ω_3`. -/
@[expose] public def coordV (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := 1 - A 2 2

/-- Coordinate `r = A_{0,2} - A_{1,2}` on `Ω_3`. -/
@[expose] public def coordR (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A 0 2 - A 1 2

/-- Coordinate `s = A_{2,0} - A_{2,1}` on `Ω_3`. -/
@[expose] public def coordS (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A 2 0 - A 2 1

/-- Coordinate `h = (A_{0,0} + A_{1,1} - A_{0,1} - A_{1,0}) / 2` on `Ω_3`. -/
@[expose] public noncomputable def coordH (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 + A 1 1 - A 0 1 - A 1 0) / 2

/-- Reconstruct every entry of `A ∈ Ω_3` from `(v, r, s, h)`. -/
public lemma doublyStochastic_fin3_entries {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    let v := coordV A
    let r := coordR A
    let s := coordS A
    let h := coordH A
    let m := 2 - v
    A 0 0 = (m - r - s + 2 * h) / 4 ∧
    A 0 1 = (m - r + s - 2 * h) / 4 ∧
    A 0 2 = (v + r) / 2 ∧
    A 1 0 = (m + r - s - 2 * h) / 4 ∧
    A 1 1 = (m + r + s + 2 * h) / 4 ∧
    A 1 2 = (v - r) / 2 ∧
    A 2 0 = (v + s) / 2 ∧
    A 2 1 = (v - s) / 2 ∧
    A 2 2 = 1 - v := by
  have hr0 := sum_row_of_mem_doublyStochastic hA 0
  have hr1 := sum_row_of_mem_doublyStochastic hA 1
  have hr2 := sum_row_of_mem_doublyStochastic hA 2
  have hc0 := sum_col_of_mem_doublyStochastic hA 0
  have hc1 := sum_col_of_mem_doublyStochastic hA 1
  have hc2 := sum_col_of_mem_doublyStochastic hA 2
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1 hc2
  dsimp only [coordV, coordR, coordS, coordH]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinate bounds for `A ∈ Ω_3`: `0 ≤ v ≤ 1`, `|r| ≤ v`, `|s| ≤ v`, `|h| ≤ 1 - v / 2`. -/
public lemma doublyStochastic_fin3_coord_bounds {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) :
    0 ≤ coordV A ∧ coordV A ≤ 1 ∧
    |coordR A| ≤ coordV A ∧ |coordS A| ≤ coordV A ∧
    |coordH A| ≤ 1 - coordV A / 2 := by
  have hnn : ∀ i j : Fin 3, 0 ≤ A i j := fun _ _ ↦ nonneg_of_mem_doublyStochastic hA
  have hr0 := sum_row_of_mem_doublyStochastic hA 0
  have hr1 := sum_row_of_mem_doublyStochastic hA 1
  have hr2 := sum_row_of_mem_doublyStochastic hA 2
  have hc2 := sum_col_of_mem_doublyStochastic hA 2
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc2
  have hv0 : 0 ≤ coordV A := by
    unfold coordV; linarith [hnn 0 2, hnn 1 2]
  have hv1 : coordV A ≤ 1 := by
    unfold coordV; linarith [hnn 2 2]
  have hr : |coordR A| ≤ coordV A := by
    rw [abs_le]; unfold coordR coordV
    constructor <;> linarith [hnn 0 2, hnn 1 2]
  have hs : |coordS A| ≤ coordV A := by
    rw [abs_le]; unfold coordS coordV
    constructor <;> linarith [hnn 2 0, hnn 2 1]
  have hh : |coordH A| ≤ 1 - coordV A / 2 := by
    rw [abs_le]; unfold coordH coordV
    constructor <;> linarith [hnn 0 0, hnn 0 1, hnn 1 0, hnn 1 1]
  exact ⟨hv0, hv1, hr, hs, hh⟩

/-! ### General transposition-edge cubic permanent formula -/

/-- Quadratic coefficient `Q_c` along the ray from `B_b` (`c = 1 - 2 b`, i.e. `x = (1 + c)/2`)
to a matrix with affine coordinates `(v, r, s, h)`. -/
@[expose] public def edgeQuad (v r s h c : ℝ) : ℝ :=
  let q := h - c
  4 * q ^ 2 - 8 * c * q * v + 9 * v ^ 2 - r ^ 2 - s ^ 2 + 4 * c * r * s

/-- Cubic coefficient `C` along the ray from `B_b` (`c = 1 - 2 b`) to `(v, r, s, h)`. -/
@[expose] public def edgeCubic (v r s h c : ℝ) : ℝ :=
  let q := h - c
  (-4) * q ^ 2 * v + 4 * q * r * s + 3 * (r ^ 2 + s ^ 2) * v - 3 * v ^ 3

/-- Endpoint polynomial `H(v, r, s, h, c) = Q_c + 2 C = 8 F(B_b, A)`. -/
@[expose] public def endpointPoly (v r s h c : ℝ) : ℝ :=
  edgeQuad v r s h c + 2 * edgeCubic v r s h c

/-- Exact expansion of `8 * per(B + w (A - B))` for `B = transpositionEdge ((1 + c)/2)` and
`A ∈ Ω_3`. -/
public lemma eight_mul_permanent_transpositionEdge_ray {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) (c w : ℝ) :
    8 * (transpositionEdge ((1 + c) / 2) + w • (A - transpositionEdge ((1 + c) / 2))).permanent =
      4 * (1 + c ^ 2) + (8 * c * (coordH A - c) - 4 * (2 + c ^ 2) * coordV A) * w +
        edgeQuad (coordV A) (coordR A) (coordS A) (coordH A) c * w ^ 2 +
        edgeCubic (coordV A) (coordR A) (coordS A) (coordH A) c * w ^ 3 := by
  have he := doublyStochastic_fin3_entries hA
  rcases he with ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩
  rw [permanent_fin3]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  simp only [transpositionEdge_eq_of, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  unfold edgeQuad edgeCubic
  ring

/-- Chord deficit along any subsegment `[B, B + u(A - B)]` of a ray from
`B = transpositionEdge ((1 + c)/2)` to `A ∈ Ω_3`:
`8 * ((1 - t) per(B) + t per(B + u(A - B)) - per((1 - t) B + t (B + u(A - B))))
  = u^2 * t * (1 - t) * (Q_c + u * (1 + t) * C)`. -/
public lemma eight_mul_chord_deficit_on_ray {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin 3)) (c u t : ℝ) :
    8 * ((1 - t) * (transpositionEdge ((1 + c) / 2)).permanent +
      t * (transpositionEdge ((1 + c) / 2) + u • (A - transpositionEdge ((1 + c) / 2))).permanent -
      ((1 - t) • transpositionEdge ((1 + c) / 2) +
        t • (transpositionEdge ((1 + c) / 2) + u • (A - transpositionEdge ((1 + c) / 2)))).permanent) =
      u ^ 2 * t * (1 - t) *
        (edgeQuad (coordV A) (coordR A) (coordS A) (coordH A) c +
          u * (1 + t) * edgeCubic (coordV A) (coordR A) (coordS A) (coordH A) c) := by
  have hcomb : (1 - t) • transpositionEdge ((1 + c) / 2) +
      t • (transpositionEdge ((1 + c) / 2) + u • (A - transpositionEdge ((1 + c) / 2))) =
      transpositionEdge ((1 + c) / 2) + (t * u) • (A - transpositionEdge ((1 + c) / 2)) := by
    ext i j; simp; ring
  have h0 := eight_mul_permanent_transpositionEdge_ray hA c 0
  have hu := eight_mul_permanent_transpositionEdge_ray hA c u
  have htu := eight_mul_permanent_transpositionEdge_ray hA c (t * u)
  rw [hcomb]
  have h0' : 8 * (transpositionEdge ((1 + c) / 2)).permanent = 4 * (1 + c ^ 2) := by
    simpa using h0
  have hlin :
      8 * ((1 - t) * (transpositionEdge ((1 + c) / 2)).permanent +
        t * (transpositionEdge ((1 + c) / 2) + u • (A - transpositionEdge ((1 + c) / 2))).permanent -
        (transpositionEdge ((1 + c) / 2) + (t * u) • (A - transpositionEdge ((1 + c) / 2))).permanent) =
      (1 - t) * (8 * (transpositionEdge ((1 + c) / 2)).permanent) +
      t * (8 * (transpositionEdge ((1 + c) / 2) + u • (A - transpositionEdge ((1 + c) / 2))).permanent) -
      8 * (transpositionEdge ((1 + c) / 2) + (t * u) • (A - transpositionEdge ((1 + c) / 2))).permanent := by
    ring
  rw [hlin, h0', hu, htu]
  ring

/-! ### Self-contained proof that `J_2 ⊕ [1]` is a non-permutation star in `Ω_3` -/

private lemma centralBlock_endpoint_nonneg {v r s h : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hr : |r| ≤ v) (hs : |s| ≤ v) (hh : |h| ≤ 1 - v / 2) :
    0 ≤ endpointPoly v r s h 0 := by
  have hE : endpointPoly v r s h 0 =
      4 * (1 - 2 * v) * h ^ 2 + 8 * h * r * s + (6 * v - 1) * (r ^ 2 + s ^ 2) +
        (9 - 6 * v) * v ^ 2 := by
    unfold endpointPoly edgeQuad edgeCubic; ring
  rw [hE]
  have hr2 : r ^ 2 ≤ v ^ 2 := by rw [← sq_abs r]; nlinarith [abs_nonneg r, hr]
  have hs2 : s ^ 2 ≤ v ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s, hs]
  have hrs2 : r ^ 2 + s ^ 2 ≤ 2 * v ^ 2 := by linarith
  have h2rs : 2 * |r * s| ≤ r ^ 2 + s ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|r| - |s|), sq_abs r, sq_abs s]
  have h8hrs : -(4 * |h| * (r ^ 2 + s ^ 2)) ≤ 8 * h * r * s := by
    have h1 : -(8 * |h| * |r * s|) ≤ 8 * h * r * s := by
      have : -(8 * |h * (r * s)|) ≤ 8 * (h * (r * s)) := by
        linarith [neg_abs_le (h * (r * s))]
      rw [abs_mul] at this
      linarith
    have h2 : 8 * |h| * |r * s| ≤ 4 * |h| * (r ^ 2 + s ^ 2) := by
      nlinarith [abs_nonneg h, h2rs]
    linarith
  by_cases hv14 : v ≤ 1 / 4
  · -- Case 1: 0 ≤ v ≤ 1/4, complete the square in h
    have h12v : 1 / 2 ≤ 1 - 2 * v := by linarith
    have hsq : 0 ≤ (2 * (1 - 2 * v) * h + 2 * r * s) ^ 2 := sq_nonneg _
    have hcs : -(4 * r ^ 2 * s ^ 2) ≤ (1 - 2 * v) * (4 * (1 - 2 * v) * h ^ 2 + 8 * h * r * s) := by
      nlinarith only [hsq]
    have hcs' : -(8 * v ^ 4) ≤ 4 * (1 - 2 * v) * h ^ 2 + 8 * h * r * s := by
      have hr2s2 : r ^ 2 * s ^ 2 ≤ v ^ 4 := by
        have : r ^ 2 * s ^ 2 ≤ v ^ 2 * v ^ 2 :=
          mul_le_mul hr2 hs2 (sq_nonneg s) (sq_nonneg v)
        linarith
      have h1 : -(4 * v ^ 4) ≤ (1 - 2 * v) * (4 * (1 - 2 * v) * h ^ 2 + 8 * h * r * s) := by
        linarith
      by_cases hsign : 0 ≤ 4 * (1 - 2 * v) * h ^ 2 + 8 * h * r * s
      · have : 0 ≤ 8 * v ^ 4 := by positivity
        linarith
      · push Not at hsign
        have hstep : (1 - 2 * v) * (4 * (1 - 2 * v) * h ^ 2 + 8 * h * r * s) ≤
            (1 / 2 : ℝ) * (4 * (1 - 2 * v) * h ^ 2 + 8 * h * r * s) :=
          mul_le_mul_of_nonpos_right h12v hsign.le
        linarith
    have hmid : -(2 * v ^ 2) ≤ (6 * v - 1) * (r ^ 2 + s ^ 2) := by
      nlinarith only [hv0, hv14, hrs2, sq_nonneg r, sq_nonneg s]
    have hlast : (15 / 2 : ℝ) * v ^ 2 ≤ (9 - 6 * v) * v ^ 2 := by
      nlinarith only [hv14, sq_nonneg v]
    have hv4 : v ^ 4 ≤ (1 / 16 : ℝ) * v ^ 2 := by
      have : v ^ 2 ≤ 1 / 16 := by nlinarith only [hv0, hv14]
      nlinarith only [this, sq_nonneg v]
    nlinarith only [hcs', hmid, hlast, hv4, sq_nonneg v]
  · push Not at hv14
    by_cases hv12 : v ≤ 1 / 2
    · -- Case 2: 1/4 < v ≤ 1/2
      have hfirst : 0 ≤ 4 * (1 - 2 * v) * h ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg h)
      have hcoeff : (8 * v - 5) * (r ^ 2 + s ^ 2) ≤ 8 * h * r * s + (6 * v - 1) * (r ^ 2 + s ^ 2) := by
        have h1 : (6 * v - 1 - 4 * |h|) * (r ^ 2 + s ^ 2) ≤
            8 * h * r * s + (6 * v - 1) * (r ^ 2 + s ^ 2) := by linarith
        have h2 : 8 * v - 5 ≤ 6 * v - 1 - 4 * |h| := by linarith
        exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
      have hneg : 8 * v - 5 ≤ 0 := by linarith
      have hstep : (8 * v - 5) * (2 * v ^ 2) ≤ (8 * v - 5) * (r ^ 2 + s ^ 2) :=
        mul_le_mul_of_nonpos_left hrs2 hneg
      have htot : (10 * v - 1) * v ^ 2 ≤
          (8 * v - 5) * (2 * v ^ 2) + (9 - 6 * v) * v ^ 2 := by
        nlinarith only [sq_nonneg v]
      have hpos : 0 ≤ (10 * v - 1) * v ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg v)
      linarith
    · -- Case 3: 1/2 < v ≤ 1
      push Not at hv12
      have h2v1 : 2 * v - 1 ≤ v ^ 2 := by nlinarith only [sq_nonneg (v - 1)]
      have hh2 : h ^ 2 ≤ (1 - v / 2) ^ 2 := by
        rw [← sq_abs h]; nlinarith [abs_nonneg h, hh]
      have hfirst : -(4 * v ^ 2 * (1 - v / 2) ^ 2) ≤ 4 * (1 - 2 * v) * h ^ 2 := by
        have h1 : (2 * v - 1) * h ^ 2 ≤ v ^ 2 * (1 - v / 2) ^ 2 :=
          mul_le_mul h2v1 hh2 (sq_nonneg h) (sq_nonneg v)
        linarith
      have hmid : (8 * v - 5) * (r ^ 2 + s ^ 2) ≤ 8 * h * r * s + (6 * v - 1) * (r ^ 2 + s ^ 2) := by
        have h1 : (6 * v - 1 - 4 * |h|) * (r ^ 2 + s ^ 2) ≤
            8 * h * r * s + (6 * v - 1) * (r ^ 2 + s ^ 2) := by linarith
        have h2 : 8 * v - 5 ≤ 6 * v - 1 - 4 * |h| := by linarith
        exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
      have hmid2 : -(2 * v ^ 2) ≤ (8 * v - 5) * (r ^ 2 + s ^ 2) := by
        by_cases h8v : 8 * v - 5 ≤ 0
        · have hstep : (8 * v - 5) * (2 * v ^ 2) ≤ (8 * v - 5) * (r ^ 2 + s ^ 2) :=
            mul_le_mul_of_nonpos_left hrs2 h8v
          have hlow : -1 ≤ 8 * v - 5 := by linarith
          nlinarith only [hstep, hlow, sq_nonneg v]
        · push Not at h8v
          have : 0 ≤ (8 * v - 5) * (r ^ 2 + s ^ 2) := mul_nonneg h8v.le (by positivity)
          nlinarith only [this, sq_nonneg v]
      have hfin : (1 - v) * (3 + v) * v ^ 2 =
          -(4 * v ^ 2 * (1 - v / 2) ^ 2) - 2 * v ^ 2 + (9 - 6 * v) * v ^ 2 := by ring
      have hpos : 0 ≤ (1 - v) * (3 + v) * v ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg v)
      linarith

/-- **Main Theorem (Central Block Star)**: `J_2 ⊕ [1] = transpositionEdge (1/2)` is a
permanental star in `Ω_3`, and is not a permutation matrix (independently recovering the disproof
of Wang's 1979 conjecture, originally refuted by Karuppan Chetty–Maria Arulraj 1998). -/
public theorem centralBlock_isPermanentalStar :
    IsPermanentalStar (transpositionEdge (1 / 2)) ∧
    ¬ ∃ σ : Equiv.Perm (Fin 3), transpositionEdge (1 / 2) = σ.permMatrix ℝ := by
  constructor
  · refine ⟨transpositionEdge_mem_doublyStochastic (by norm_num) (by norm_num),
      fun A hA t ht0 ht1 ↦ ?_⟩
    obtain ⟨hv0, hv1, hr, hs, hh⟩ := doublyStochastic_fin3_coord_bounds hA
    have hdef := eight_mul_chord_deficit_on_ray hA 0 1 t
    have hhalf : ((1 + (0 : ℝ)) / 2) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at hdef
    have hAu : transpositionEdge (1 / 2) + (1 : ℝ) • (A - transpositionEdge (1 / 2)) = A := by
      ext i j; simp
    rw [hAu] at hdef
    set v := coordV A
    set r := coordR A
    set s := coordS A
    set h := coordH A
    have hQ : 0 ≤ edgeQuad v r s h 0 := by
      have hr2 : r ^ 2 ≤ v ^ 2 := by rw [← sq_abs r]; nlinarith [abs_nonneg r, hr]
      have hs2 : s ^ 2 ≤ v ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s, hs]
      unfold edgeQuad
      nlinarith only [sq_nonneg h, hr2, hs2, sq_nonneg v]
    have hE : 0 ≤ endpointPoly v r s h 0 := centralBlock_endpoint_nonneg hv0 hv1 hr hs hh
    have hbrack : 0 ≤ edgeQuad v r s h 0 + 1 * (1 + t) * edgeCubic v r s h 0 := by
      have hconv : edgeQuad v r s h 0 + 1 * (1 + t) * edgeCubic v r s h 0 =
          ((1 - t) / 2) * edgeQuad v r s h 0 + ((1 + t) / 2) * endpointPoly v r s h 0 := by
        unfold endpointPoly; ring
      rw [hconv]
      nlinarith only [ht0, ht1, hQ, hE]
    have hprod : 0 ≤ (1 : ℝ) ^ 2 * t * (1 - t) *
        (edgeQuad v r s h 0 + 1 * (1 + t) * edgeCubic v r s h 0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (by linarith)) hbrack
    linarith
  · rintro ⟨σ, hσ⟩
    have h00 := congrFun (congrFun hσ 0) 0
    simp only [transpositionEdge_eq_of, permMatrix_apply, Matrix.cons_val_zero] at h00
    split_ifs at h00 <;> norm_num at h00

end PermanentalStars
