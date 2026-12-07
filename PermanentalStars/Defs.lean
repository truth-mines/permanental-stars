module

public import PermanentalStars.ChallengeDefs

/-!
# Basic Properties of Permanental Stars, Permutation Invariance, and Block Direct Sums

This module develops supporting lemmas over the core definitions in
`PermanentalStars.ChallengeDefs`:
* permutation matrix properties, row/column permutation invariance
  (`isPermanentalStar_submatrix_iff`, `isPermanentalStar_reindex_iff`);
* block direct sum algebra and permanent multiplicativity (`permanent_blockDiag`);
* doubly stochastic membership and explicit formulas for `twoByTwoEdge`, `transpositionEdge`,
  `cycleEdge`, and `3 × 3` permanents (`permanent_fin3`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

public section

namespace PermanentalStars

/-! ### Basic properties of `permMatrix`, `submatrix`, and `IsPermanentalStar` -/

lemma permMatrix_apply {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) (i j : n) :
    (σ.permMatrix ℝ) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

lemma submatrix_one_eq_permMatrix {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) :
    (1 : Matrix n n ℝ).submatrix σ id = σ.permMatrix ℝ := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply]

lemma submatrix_mem_doublyStochastic_iff {n : Type*} [Fintype n] [DecidableEq n]
    (σ τ : Equiv.Perm n) {M : Matrix n n ℝ} :
    M.submatrix σ τ ∈ doublyStochastic ℝ n ↔ M ∈ doublyStochastic ℝ n := by
  simpa [Matrix.reindex_apply] using
    (reindex_mem_doublyStochastic_iff (R := ℝ) (M := M) (e₁ := σ.symm) (e₂ := τ.symm))

lemma permanent_submatrix_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (σ τ : Equiv.Perm n) (M : Matrix n n ℝ) :
    (M.submatrix σ τ).permanent = M.permanent := by
  have h1 : M.submatrix σ τ = (M.submatrix σ id).submatrix id τ := by
    ext i j; rfl
  rw [h1, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

lemma permanent_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m ℝ) :
    (M.reindex e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.permCongr e).symm _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e.symm _ _ fun i ↦ ?_
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.permCongr_symm, Equiv.permCongr_apply]

lemma permanent_permMatrix {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    (σ.permMatrix ℝ).permanent = 1 := by
  rw [← submatrix_one_eq_permMatrix, Matrix.permanent_permute_cols, Matrix.permanent_one]

lemma isPermanentalStar_submatrix_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    {B : Matrix (Fin n) (Fin n) ℝ} :
    IsPermanentalStar (B.submatrix σ τ) ↔ IsPermanentalStar B := by
  constructor
  · rintro ⟨hB_ds, hB⟩
    refine ⟨(submatrix_mem_doublyStochastic_iff σ τ).mp hB_ds, fun A hA t ht0 ht1 ↦ ?_⟩
    have hA' : A.submatrix σ τ ∈ doublyStochastic ℝ (Fin n) :=
      (submatrix_mem_doublyStochastic_iff σ τ).mpr hA
    have h := hB (A.submatrix σ τ) hA' t ht0 ht1
    have hcomb : (1 - t) • B.submatrix σ τ + t • A.submatrix σ τ =
        ((1 - t) • B + t • A).submatrix σ τ := by
      ext i j; simp
    rw [hcomb, permanent_submatrix_equiv, permanent_submatrix_equiv, permanent_submatrix_equiv] at h
    exact h
  · rintro ⟨hB_ds, hB⟩
    refine ⟨(submatrix_mem_doublyStochastic_iff σ τ).mpr hB_ds, fun A hA t ht0 ht1 ↦ ?_⟩
    have hA' : A.submatrix σ.symm τ.symm ∈ doublyStochastic ℝ (Fin n) :=
      (submatrix_mem_doublyStochastic_iff σ.symm τ.symm).mpr hA
    have h := hB (A.submatrix σ.symm τ.symm) hA' t ht0 ht1
    have hcomb : ((1 - t) • B + t • A.submatrix σ.symm τ.symm).submatrix σ τ =
        (1 - t) • B.submatrix σ τ + t • A := by
      ext i j; simp
    rw [← permanent_submatrix_equiv σ τ ((1 - t) • B + t • A.submatrix σ.symm τ.symm),
      hcomb, ← permanent_submatrix_equiv σ τ B,
      permanent_submatrix_equiv σ.symm τ.symm A] at h
    exact h

lemma isPermanentalStar_reindex_iff {m n : ℕ} (e : Fin m ≃ Fin n)
    {B : Matrix (Fin m) (Fin m) ℝ} :
    IsPermanentalStar (B.reindex e e) ↔ IsPermanentalStar B := by
  constructor
  · rintro ⟨hB_ds, hB⟩
    refine ⟨(reindex_mem_doublyStochastic_iff (e₁ := e) (e₂ := e)).mp hB_ds, fun A hA t ht0 ht1 ↦ ?_⟩
    have hA' : A.reindex e e ∈ doublyStochastic ℝ (Fin n) :=
      (reindex_mem_doublyStochastic_iff (e₁ := e) (e₂ := e)).mpr hA
    have h := hB (A.reindex e e) hA' t ht0 ht1
    have hcomb : (1 - t) • B.reindex e e + t • A.reindex e e =
        ((1 - t) • B + t • A).reindex e e := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hcomb, permanent_reindex, permanent_reindex, permanent_reindex] at h
    exact h
  · rintro ⟨hB_ds, hB⟩
    refine ⟨(reindex_mem_doublyStochastic_iff (e₁ := e) (e₂ := e)).mpr hB_ds, fun A hA t ht0 ht1 ↦ ?_⟩
    have hA' : A.reindex e.symm e.symm ∈ doublyStochastic ℝ (Fin m) :=
      (reindex_mem_doublyStochastic_iff (e₁ := e.symm) (e₂ := e.symm)).mpr hA
    have h := hB (A.reindex e.symm e.symm) hA' t ht0 ht1
    have hcomb : ((1 - t) • B + t • A.reindex e.symm e.symm).reindex e e =
        (1 - t) • B.reindex e e + t • A := by
      ext i j; simp [Matrix.reindex_apply]
    rw [← permanent_reindex e ((1 - t) • B + t • A.reindex e.symm e.symm),
      hcomb, ← permanent_reindex e B, permanent_reindex e.symm A] at h
    exact h

/-! ### Block direct sums and permanent multiplicativity -/

lemma blockDiag_one {m k : ℕ} :
    blockDiag (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  ext i j
  simp only [blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rcases h1 : finSumFinEquiv.symm i with a | a <;>
  rcases h2 : finSumFinEquiv.symm j with b | b <;>
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply]
  · have : a = b ↔ i = j := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, h1, h2]
      simp
    simp [this]
  · have : i ≠ j := by
      intro hij; rw [hij, h2] at h1; cases h1
    simp [this]
  · have : i ≠ j := by
      intro hij; rw [hij, h2] at h1; cases h1
    simp [this]
  · have : a = b ↔ i = j := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, h1, h2]
      simp
    simp [this]

lemma blockDiag_add {m k : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
    (B₁ B₂ : Matrix (Fin k) (Fin k) ℝ) :
    blockDiag (A₁ + A₂) (B₁ + B₂) = blockDiag A₁ B₁ + blockDiag A₂ B₂ := by
  ext i j
  simp only [blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

lemma blockDiag_smul {m k : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ) :
    blockDiag (c • A) (c • B) = c • blockDiag A B := by
  ext i j
  simp only [blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

lemma blockDiag_mem_doublyStochastic {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin m))
    (hB : B ∈ doublyStochastic ℝ (Fin k)) :
    blockDiag A B ∈ doublyStochastic ℝ (Fin (m + k)) := by
  unfold blockDiag
  rw [reindex_mem_doublyStochastic_iff, mem_doublyStochastic_iff_sum]
  rw [mem_doublyStochastic_iff_sum] at hA hB
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) (j | j) <;> simp [hA.1, hB.1]
  · rintro (i | i)
    · simp [Fintype.sum_sum_type, hA.2.1 i]
    · simp [Fintype.sum_sum_type, hB.2.1 i]
  · rintro (j | j)
    · simp [Fintype.sum_sum_type, hA.2.2 j]
    · simp [Fintype.sum_sum_type, hB.2.2 j]

/-- The permanent of a block direct sum equals the product of the permanents of the blocks. -/
theorem permanent_blockDiag {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ) :
    (blockDiag A B).permanent = A.permanent * B.permanent := by
  unfold blockDiag
  rw [permanent_reindex]
  unfold Matrix.permanent
  let P : Equiv.Perm (Fin m ⊕ Fin k) → Prop := fun σ ↦ ∀ i : Fin m, (σ (Sum.inl i)).isLeft
  have hzero : ∀ σ : Equiv.Perm (Fin m ⊕ Fin k), ¬ P σ →
      ∏ x : Fin m ⊕ Fin k, Matrix.fromBlocks A 0 0 B (σ x) x = 0 := by
    intro σ hnot
    dsimp only [P] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) ?_
    cases h : σ (Sum.inl i) with
    | inl a => simp [h] at hi
    | inr b => simp
  have hsub : ∑ σ : Equiv.Perm (Fin m ⊕ Fin k),
      ∏ x : Fin m ⊕ Fin k, Matrix.fromBlocks A 0 0 B (σ x) x =
      ∑ σ ∈ Finset.univ.filter P,
      ∏ x : Fin m ⊕ Fin k, Matrix.fromBlocks A 0 0 B (σ x) x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot ↦ ?_
    exact hzero σ (by simpa using hnot)
  rw [hsub, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_nbij (fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin k) ↦ Equiv.sumCongr p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp⟩
  · intro p _ q _ heq
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun i ↦ ?_)
    · have := congrFun (congrArg DFunLike.coe heq) (Sum.inl i)
      simpa using this
    · have := congrFun (congrArg DFunLike.coe heq) (Sum.inr i)
      simpa using this
  · intro σ hσ
    have hP : P σ := (Finset.mem_filter.mp hσ).2
    have hL : ∀ i : Fin m, ∃ j : Fin m, σ (Sum.inl i) = Sum.inl j := fun i ↦ by
      cases hx : σ (Sum.inl i) with
      | inl j => exact ⟨j, rfl⟩
      | inr j => exfalso; simpa [hx] using hP i
    choose f hf using hL
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
      Sum.inl.inj (σ.injective (by rw [hf, hf, heq]))
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    have hR : ∀ j : Fin k, ∃ l : Fin k, σ (Sum.inr j) = Sum.inr l := fun j ↦ by
      cases hx : σ (Sum.inr j) with
      | inr l => exact ⟨l, rfl⟩
      | inl a =>
        exfalso
        obtain ⟨i, hi⟩ := hf_bij.2 a
        exact Sum.inl_ne_inr (σ.injective (by rw [hf, hi, hx]))
    choose g hg using hR
    have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦
      Sum.inr.inj (σ.injective (by rw [hg, hg, heq]))
    have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
    refine ⟨(Equiv.ofBijective f hf_bij, Equiv.ofBijective g hg_bij), Finset.mem_univ _, ?_⟩
    ext (i | j)
    · exact (hf i).symm
    · exact (hg j).symm
  · intro p _
    rw [Fintype.prod_sum_type]
    simp

/-! ### Explicit formulas for `twoByTwoEdge`, `transpositionEdge`, `cycleEdge`, and `3 × 3` permanents -/

lemma twoByTwoEdge_mem_doublyStochastic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    twoByTwoEdge x ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [twoByTwoEdge] <;> linarith
  · intro i
    fin_cases i <;> simp [twoByTwoEdge, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> simp [twoByTwoEdge, Fin.sum_univ_two]

lemma transpositionEdge_mem_doublyStochastic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    transpositionEdge x ∈ doublyStochastic ℝ (Fin 3) :=
  blockDiag_mem_doublyStochastic (twoByTwoEdge_mem_doublyStochastic hx0 hx1)
    (one_mem (doublyStochastic ℝ (Fin 1)))

lemma transpositionEdge_eq_of {x : ℝ} :
    transpositionEdge x = ![![x, 1 - x, 0], ![1 - x, x, 0], ![0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma cycleEdge_mem_doublyStochastic {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    cycleEdge a ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [cycleEdge] <;> linarith
  · intro i
    fin_cases i <;> simp [cycleEdge, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> simp [cycleEdge, Fin.sum_univ_three]

lemma isPermanentalStar_transpositionEdge_one_sub (x : ℝ) :
    IsPermanentalStar (transpositionEdge (1 - x)) ↔ IsPermanentalStar (transpositionEdge x) := by
  have heq : transpositionEdge (1 - x) =
      (transpositionEdge x).submatrix (Equiv.swap (0 : Fin 3) 1) (1 : Equiv.Perm (Fin 3)) := by
    rw [transpositionEdge_eq_of, transpositionEdge_eq_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix, Equiv.swap_apply_def]
  rw [heq]
  exact isPermanentalStar_submatrix_iff (Equiv.swap (0 : Fin 3) 1) (1 : Equiv.Perm (Fin 3))

/-- Explicit expansion of the permanent of a `3 × 3` matrix as the sum of its six permutation
products. -/
lemma permanent_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.permanent =
      M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 2 1 * M 1 2 +
      M 1 0 * M 0 1 * M 2 2 + M 1 0 * M 2 1 * M 0 2 +
      M 2 0 * M 0 1 * M 1 2 + M 2 0 * M 1 1 * M 0 2 := by
  unfold Matrix.permanent
  let p1 : Equiv.Perm (Fin 3) := 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let p6 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p1, p2, p3, p4, p5, p6} := by
    decide
  rw [huniv]
  have h1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h2 : p2 ∉ ({p3, p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h3 : p3 ∉ ({p4, p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h4 : p4 ∉ ({p5, p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h5 : p5 ∉ ({p6} : Finset (Equiv.Perm (Fin 3))) := by decide
  simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton, Fin.prod_univ_three]
  have e1 : p1 0 = 0 ∧ p1 1 = 1 ∧ p1 2 = 2 := by decide
  have e2 : p2 0 = 0 ∧ p2 1 = 2 ∧ p2 2 = 1 := by decide
  have e3 : p3 0 = 1 ∧ p3 1 = 0 ∧ p3 2 = 2 := by decide
  have e4 : p4 0 = 1 ∧ p4 1 = 2 ∧ p4 2 = 0 := by decide
  have e5 : p5 0 = 2 ∧ p5 1 = 0 ∧ p5 2 = 1 := by decide
  have e6 : p6 0 = 2 ∧ p6 1 = 1 ∧ p6 2 = 0 := by decide
  rw [e1.1, e1.2.1, e1.2.2, e2.1, e2.2.1, e2.2.2, e3.1, e3.2.1, e3.2.2,
    e4.1, e4.2.1, e4.2.2, e5.1, e5.2.1, e5.2.2, e6.1, e6.2.1, e6.2.2]
  ring

end PermanentalStars
