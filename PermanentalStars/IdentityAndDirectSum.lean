module

public import PermanentalStars.ChallengeDefs
import PermanentalStars.Defs

/-!
# Identity Star Theorem, Direct-Sum Disproof, and Endpoint Exclusions

This module proves:
* `isPermanentalStar_one`: the identity matrix `I_m` is a permanental star in every order `m`, via
  a pure finite-sum coupling corresponding to a randomized-bijection argument.
* `isPermanentalStar_permMatrix`: every permutation matrix is a permanental star in every order.
* `isPermanentalStar_of_order_one` and `isPermanentalStar_of_order_two`: every doubly stochastic
  matrix of order `1` or `2` is a permanental star (minimality of order `3`).
* `witness_midpoint_excess` and `directSum_disproof`: for every `n ≥ 3`,
  `S(19/20) ∈ Ω_2` and `I_{n-2} ∈ Ω_{n-2}` are stars whose direct sum fails against
  `cycleEdge (1/25) ⊕ I_{n-3}` at `t = 1/2` with exact excess `1/200000`, disproving Karuppan
  Chetty–Maria Arulraj (1998) Theorem 2.1 and Conjecture 4.1 (and Cheon–Wanless Conjecture 29′
  sufficiency).
* `transpositionEdge_not_star_of_sub_mem_Ioo` and `transpositionEdge_not_star_of_outer`:
  `S(x) ⊕ [1]` is not a star for any `x ∈ (0, 1/16) ∪ (15/16, 1)`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace PermanentalStars

/-! ### All-order identity star theorem via finite-sum coupling -/

private def mixMap {m : ℕ} (S : Finset (Fin m)) (f : Fin m → Fin m) : Fin m → Fin m :=
  fun i ↦ if i ∈ S then i else f i

private lemma sum_pow_card_compl {m : ℕ} (t : ℝ) :
    ∑ S : Finset (Fin m), (1 - t) ^ S.card * t ^ Sᶜ.card = 1 := by
  have h := Finset.prod_add (fun _ : Fin m ↦ (1 - t)) (fun _ : Fin m ↦ t) (Finset.univ : Finset (Fin m))
  have h1 : ∏ _i : Fin m, ((1 - t) + t) = 1 := by simp
  rw [h1, Finset.powerset_univ] at h
  conv_rhs => rw [h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsdiff : Finset.univ \ S = Sᶜ := by ext x; simp
  rw [hsdiff, Finset.prod_const, Finset.prod_const]

private lemma sum_pow_card_compl_filter_mem {m : ℕ} (t : ℝ) (j : Fin m) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ j ∈ S),
      (1 - t) ^ S.card * t ^ Sᶜ.card = 1 - t := by
  let U : Finset (Fin m) := Finset.univ.erase j
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ j ∈ S),
      (1 - t) ^ S.card * t ^ Sᶜ.card =
      ∑ T ∈ U.powerset, (1 - t) ^ (insert j T).card * t ^ (insert j T)ᶜ.card := by
    symm
    refine Finset.sum_nbij (fun T ↦ insert j T) ?_ ?_ ?_ ?_
    · intro T _; simp
    · intro T₁ hT₁ T₂ hT₂ heq
      have hj1 : j ∉ T₁ := fun hj ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ hj)).1 rfl
      have hj2 : j ∉ T₂ := fun hj ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ hj)).1 rfl
      have := congrArg (fun S ↦ S.erase j) heq
      simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
    · intro S hS
      have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
      refine ⟨S.erase j, ?_, Finset.insert_erase hjS⟩
      simp only [Finset.mem_coe, Finset.mem_powerset]
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ T ∈ U.powerset,
      (1 - t) ^ (insert j T).card * t ^ (insert j T)ᶜ.card =
      (1 - t) * ((1 - t) ^ T.card * t ^ (U \ T).card) := by
    intro T hT
    have hjT : j ∉ T := fun hj ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hj)).1 rfl
    have hcard : (insert j T).card = T.card + 1 := Finset.card_insert_of_notMem hjT
    have hcompl : (insert j T)ᶜ = U \ T := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ, and_true, U, not_or]
    rw [hcard, hcompl, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hpow := Finset.prod_add (fun _ : Fin m ↦ (1 - t)) (fun _ : Fin m ↦ t) U
  have h1 : ∏ _i ∈ U, ((1 - t) + t) = 1 := by simp
  rw [h1] at hpow
  have hsum : ∑ T ∈ U.powerset, (1 - t) ^ T.card * t ^ (U \ T).card = 1 := by
    conv_rhs => rw [hpow]
    refine Finset.sum_congr rfl fun T _ ↦ by simp
  rw [hsum, mul_one]

private lemma sum_prod_of_mixMap_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin m)) (S : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    (∑ f : Fin m → Fin m, if mixMap S f = ⇑σ then ∏ i : Fin m, A (f i) i else 0) =
      if ∀ i ∈ S, σ i = i then ∏ i ∈ Sᶜ, A (σ i) i else 0 := by
  split_ifs with hfix
  · let g : Fin m → Fin m → ℝ := fun i j ↦
      if i ∈ S then A j i else if j = σ i then A j i else 0
    have hprod_eq : ∀ f : Fin m → Fin m,
        (if mixMap S f = ⇑σ then ∏ i : Fin m, A (f i) i else 0) = ∏ i : Fin m, g i (f i) := by
      intro f
      split_ifs with hmf
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [g]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
        · have hfi : f i = σ i := by
            have := congrFun hmf i
            simpa [mixMap, hi] using this
          simp only [hi, hfi, ↓reduceIte]
      · have hex : ∃ i : Fin m, i ∉ S ∧ f i ≠ σ i := by
          by_contra hall
          push Not at hall
          apply hmf
          funext i
          by_cases hi : i ∈ S
          · simp [mixMap, hi, hfix i hi]
          · simp [mixMap, hi, hall i hi]
        obtain ⟨i₀, hi₀S, hfi₀⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀S, hfi₀])
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum]
    have hcol : ∀ i : Fin m, ∑ j : Fin m, g i j = if i ∈ S then 1 else A (σ i) i := by
      intro i
      by_cases hi : i ∈ S
      · simp [g, hi, sum_col_of_mem_doublyStochastic hA i]
      · simp [g, hi]
    simp_rw [hcol]
    rw [← Finset.prod_mul_prod_compl S]
    have hS1 : ∏ i ∈ S, (if i ∈ S then (1 : ℝ) else A (σ i) i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [hi]
    rw [hS1, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
  · refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hne : mixMap S f ≠ ⇑σ := by
      intro hmf
      apply hfix
      intro i hi
      have := congrFun hmf i
      simpa [mixMap, hi] using this.symm
    simp [hne]

/-- The identity matrix `I_m` is a permanental star in every order `m`. -/
public theorem isPermanentalStar_one {m : ℕ} : IsPermanentalStar (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine ⟨one_mem _, fun A hA t ht0 ht1 ↦ ?_⟩
  classical
  -- Step 1: exact coupling identity
  have hcoup : ((1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • A).permanent =
      ∑ f : Fin m → Fin m, (∏ i : Fin m, A (f i) i) *
        ∑ S : Finset (Fin m), if Function.Bijective (mixMap S f) then
          (1 - t) ^ S.card * t ^ Sᶜ.card else 0 := by
    have h1 : ((1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • A).permanent =
        ∑ σ : Equiv.Perm (Fin m), ∑ S : Finset (Fin m),
          ((1 - t) ^ S.card * t ^ Sᶜ.card) *
            (if ∀ i ∈ S, σ i = i then ∏ i ∈ Sᶜ, A (σ i) i else 0) := by
      unfold Matrix.permanent
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hterm : (∏ i : Fin m, ((1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • A) (σ i) i) =
          ∏ i : Fin m, ((1 - t) * (if σ i = i then 1 else 0) + t * A (σ i) i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Matrix.one_apply]
      rw [hterm, Finset.prod_add, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hsdiff : Finset.univ \ S = Sᶜ := by ext x; simp
      rw [hsdiff, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const]
      split_ifs with hfix
      · have h1s : (∏ i ∈ S, if σ i = i then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [hfix i hi]
        rw [h1s, mul_one]; ring
      · push Not at hfix
        obtain ⟨i₀, hi₀S, hi₀ne⟩ := hfix
        have h0s : (∏ i ∈ S, if σ i = i then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hi₀S (by simp [hi₀ne])
        rw [h0s]; ring
    rw [h1]
    simp_rw [← sum_prod_of_mixMap_eq A hA]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := (Finset.univ : Finset (Fin m → Fin m)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hbij : Function.Bijective (mixMap S f)
    · simp only [hbij, ↓reduceIte]
      let σ₀ : Equiv.Perm (Fin m) := Equiv.ofBijective (mixMap S f) hbij
      have huniq : ∀ σ : Equiv.Perm (Fin m), mixMap S f = ⇑σ ↔ σ = σ₀ := fun σ ↦ by
        constructor
        · intro h; exact Equiv.ext fun i ↦ (congrFun h i).symm
        · intro h; subst h; rfl
      have hsum : ∑ σ : Equiv.Perm (Fin m),
          ((1 - t) ^ S.card * t ^ Sᶜ.card) *
            (if mixMap S f = ⇑σ then ∏ i : Fin m, A (f i) i else 0) =
          ((1 - t) ^ S.card * t ^ Sᶜ.card) * (∏ i : Fin m, A (f i) i) := by
        rw [Finset.sum_eq_single σ₀]
        · simp [σ₀]
        · intro σ _ hne
          have hne' : mixMap S f ≠ ⇑σ := mt (huniq σ).mp hne
          simp [hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]; ring
    · simp only [hbij, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hne : mixMap S f ≠ ⇑σ := fun heq ↦ hbij (heq ▸ σ.bijective)
      simp [hne]
  -- Step 2: per-map upper bound
  have hmap_bound : ∀ f : Fin m → Fin m,
      (∑ S : Finset (Fin m), if Function.Bijective (mixMap S f) then
        (1 - t) ^ S.card * t ^ Sᶜ.card else 0) ≤
      if Function.Bijective f then 1 else 1 - t := by
    intro f
    have hw_nn : ∀ S : Finset (Fin m), 0 ≤ (1 - t) ^ S.card * t ^ Sᶜ.card := fun S ↦
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg ht0 _)
    by_cases hbij : Function.Bijective f
    · simp only [hbij, ↓reduceIte]
      conv_rhs => rw [← sum_pow_card_compl (m := m) t]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hw_nn S
    · simp only [hbij, ↓reduceIte]
      have hnsurj : ¬ Function.Surjective f := fun hs ↦
        hbij ⟨(Finite.injective_iff_surjective).mpr hs, hs⟩
      unfold Function.Surjective at hnsurj
      push Not at hnsurj
      obtain ⟨j, hj⟩ := hnsurj
      have hsub : ∑ S : Finset (Fin m),
          (if Function.Bijective (mixMap S f) then (1 - t) ^ S.card * t ^ Sᶜ.card else 0) ≤
          ∑ S : Finset (Fin m),
          (if j ∈ S then (1 - t) ^ S.card * t ^ Sᶜ.card else 0) := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        by_cases hSbij : Function.Bijective (mixMap S f)
        · have hjS : j ∈ S := by
            obtain ⟨i, hi⟩ := hSbij.2 j
            by_cases hiS : i ∈ S
            · have : i = j := by simpa [mixMap, hiS] using hi
              rwa [← this]
            · exfalso
              have : f i = j := by simpa [mixMap, hiS] using hi
              exact hj i this
          simp only [hSbij, hjS, ↓reduceIte, le_rfl]
        · simp only [hSbij, ↓reduceIte]
          split_ifs
          · exact hw_nn S
          · exact le_rfl
      have hfilt : ∑ S : Finset (Fin m),
          (if j ∈ S then (1 - t) ^ S.card * t ^ Sᶜ.card else 0) = 1 - t := by
        rw [← Finset.sum_filter]
        exact sum_pow_card_compl_filter_mem t j
      exact hsub.trans_eq hfilt
  -- Step 3: sum over all maps f : Fin m → Fin m
  have hsum_all : ∑ f : Fin m → Fin m, ∏ i : Fin m, A (f i) i = 1 := by
    let g : Fin m → Fin m → ℝ := fun i j ↦ A j i
    change ∑ f : Fin m → Fin m, ∏ i : Fin m, g i (f i) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ sum_col_of_mem_doublyStochastic hA i
  have hsum_bij : ∑ f : Fin m → Fin m,
      (if Function.Bijective f then ∏ i : Fin m, A (f i) i else 0) = A.permanent := by
    unfold Matrix.permanent
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin m) ↦ (⇑σ : Fin m → Fin m)) ?_ ?_ ?_ ?_
    · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
    · intro σ₁ _ σ₂ _ h; exact Equiv.coe_fn_injective h
    · intro f hf
      have hbij : Function.Bijective f := (Finset.mem_filter.mp hf).2
      exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hcoup, Matrix.permanent_one, mul_one]
  calc
    ∑ f : Fin m → Fin m, (∏ i : Fin m, A (f i) i) *
        ∑ S : Finset (Fin m), (if Function.Bijective (mixMap S f) then
          (1 - t) ^ S.card * t ^ Sᶜ.card else 0)
      ≤ ∑ f : Fin m → Fin m, (∏ i : Fin m, A (f i) i) *
          (if Function.Bijective f then 1 else 1 - t) := by
        refine Finset.sum_le_sum fun f _ ↦
          mul_le_mul_of_nonneg_left (hmap_bound f)
            (Finset.prod_nonneg fun i _ ↦ nonneg_of_mem_doublyStochastic hA)
    _ = ∑ f : Fin m → Fin m,
          (t * (if Function.Bijective f then ∏ i : Fin m, A (f i) i else 0) +
           (1 - t) * (∏ i : Fin m, A (f i) i)) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> ring
    _ = t * A.permanent + (1 - t) * 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_bij, hsum_all]
    _ = (1 - t) + t * A.permanent := by ring

/-- Every permutation matrix is a permanental star in every order `m`. -/
public theorem isPermanentalStar_permMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsPermanentalStar (σ.permMatrix ℝ) := by
  rw [← submatrix_one_eq_permMatrix]
  exact (isPermanentalStar_submatrix_iff σ (1 : Equiv.Perm (Fin m))).mpr isPermanentalStar_one

/-! ### Minimality: all doubly stochastic matrices of orders `1` and `2` are stars -/

public theorem isPermanentalStar_of_order_one (B : Matrix (Fin 1) (Fin 1) ℝ)
    (hB : B ∈ doublyStochastic ℝ (Fin 1)) : IsPermanentalStar B := by
  have hBeq : B = 1 := by
    ext i j
    fin_cases i; fin_cases j
    have := sum_row_of_mem_doublyStochastic hB 0
    simpa [Fin.sum_univ_one] using this
  rw [hBeq]
  exact isPermanentalStar_one

private lemma permanent_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  unfold Matrix.permanent
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv]
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
    decide
  rw [Finset.sum_insert hne, Finset.sum_singleton, Fin.prod_univ_two, Fin.prod_univ_two]
  have e1 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
  simp [e1.1, e1.2]

private lemma eq_twoByTwoEdge_of_mem_doublyStochastic {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin 2)) : M = twoByTwoEdge (M 0 0) := by
  have hr0 := sum_row_of_mem_doublyStochastic hM 0
  have hr1 := sum_row_of_mem_doublyStochastic hM 1
  have hc0 := sum_col_of_mem_doublyStochastic hM 0
  simp only [Fin.sum_univ_two] at hr0 hr1 hc0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoByTwoEdge] <;> linarith

public theorem isPermanentalStar_of_order_two (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B ∈ doublyStochastic ℝ (Fin 2)) : IsPermanentalStar B := by
  refine ⟨hB, fun A hA t ht0 ht1 ↦ ?_⟩
  have hBeq := eq_twoByTwoEdge_of_mem_doublyStochastic hB
  have hAeq := eq_twoByTwoEdge_of_mem_doublyStochastic hA
  set x := B 0 0
  set y := A 0 0
  have hcomb : (1 - t) • B + t • A = twoByTwoEdge ((1 - t) * x + t * y) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hBeq, hAeq]
    fin_cases i <;> fin_cases j <;> simp [twoByTwoEdge] <;> ring
  have hper : ∀ z : ℝ, (twoByTwoEdge z).permanent = z ^ 2 + (1 - z) ^ 2 := fun z ↦ by
    rw [permanent_fin2]; simp [twoByTwoEdge]; ring
  rw [hcomb, hBeq, hAeq, hper, hper, hper]
  have hgap : (1 - t) * (x ^ 2 + (1 - x) ^ 2) + t * (y ^ 2 + (1 - y) ^ 2) -
      (((1 - t) * x + t * y) ^ 2 + (1 - ((1 - t) * x + t * y)) ^ 2) =
      2 * t * (1 - t) * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ 2 * t * (1 - t) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) (by linarith)) (sq_nonneg _)
  linarith

/-! ### Exact witness and endpoint exclusions on the transposition edge -/

/-- Exact permanent chord excess between `B = S(1 - b) ⊕ [1]` and `A = cycleEdge a` at `t = 1 - s`. -/
public lemma edge_pair_chord_excess (b a s : ℝ) :
    (s • transpositionEdge (1 - b) + (1 - s) • cycleEdge a).permanent -
      (s * (transpositionEdge (1 - b)).permanent + (1 - s) * (cycleEdge a).permanent) =
      s * (1 - s) *
        (-(2 * b ^ 2 - 5 * b * a + (3 + 2 * b) * a ^ 2) + s * (2 * b * a * (a - b))) := by
  rw [permanent_fin3, permanent_fin3, permanent_fin3]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [transpositionEdge_eq_of, cycleEdge,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The concrete witness `B = S(19/20) ⊕ [1]`, `A = cycleEdge (1/25)`, `t = 1/2` has exact
midpoint excess `1/200000`. -/
public theorem witness_midpoint_excess :
    ((1 / 2 : ℝ) • transpositionEdge (19 / 20) + (1 / 2 : ℝ) • cycleEdge (1 / 25)).permanent -
      ((1 / 2 : ℝ) * (transpositionEdge (19 / 20)).permanent +
       (1 / 2 : ℝ) * (cycleEdge (1 / 25)).permanent) = 1 / 200000 := by
  have h := edge_pair_chord_excess (1 / 20) (1 / 25) (1 / 2)
  norm_num at h ⊢
  linarith

/-- For every `b ∈ (0, 1/16)`, `transpositionEdge (1 - b)` is not a permanental star. -/
public theorem transpositionEdge_not_star_of_sub_mem_Ioo {b : ℝ} (hb0 : 0 < b) (hb16 : b < 1 / 16) :
    ¬ IsPermanentalStar (transpositionEdge (1 - b)) := by
  rintro ⟨_, hstar⟩
  set a : ℝ := 5 * b / (2 * (3 + 2 * b))
  have hden_pos : 0 < 2 * (3 + 2 * b) := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hden_pos.le
  have ha1 : a ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  have hA_ds : cycleEdge a ∈ doublyStochastic ℝ (Fin 3) := cycleEdge_mem_doublyStochastic ha0 ha1
  set F : ℝ := 2 * b ^ 2 - 5 * b * a + (3 + 2 * b) * a ^ 2
  have hF_eq : F = b ^ 2 * (16 * b - 1) / (4 * (3 + 2 * b)) := by
    dsimp only [F, a]
    field_simp [(by linarith : (3 + 2 * b) ≠ 0)]
    ring
  have hF_neg : F < 0 := by
    rw [hF_eq]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hb0) (by linarith))
      (by linarith)
  set R : ℝ := 2 * b * a * (a - b)
  set s : ℝ := min (1 / 2) ((-F) / (2 * (|R| + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
  have hs_le_bound : s ≤ (-F) / (2 * (|R| + 1)) := min_le_right _ _
  have hs_lt1 : s < 1 := by linarith
  have ht0 : 0 ≤ 1 - s := by linarith
  have ht1 : 1 - s ≤ 1 := by linarith
  have hle := hstar (cycleEdge a) hA_ds (1 - s) ht0 ht1
  have hexcess := edge_pair_chord_excess b a s
  have h1ms : 1 - (1 - s) = s := by ring
  rw [h1ms] at hle
  have hR_bound : s * |R| ≤ (-F) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hs_le_bound (abs_nonneg R)
    have hstep : (-F) / (2 * (|R| + 1)) * |R| ≤ (-F) / 2 := by
      have hpos : 0 < 2 * (|R| + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg R]
    exact hmul.trans hstep
  have hsR_ge : -((-F) / 2) ≤ s * R := by
    have h1 : -|R| ≤ R := neg_abs_le R
    have h2 : s * (-|R|) ≤ s * R := mul_le_mul_of_nonneg_left h1 hs_pos.le
    linarith
  have hbracket_pos : 0 < -F + s * R := by linarith
  have hprod_pos : 0 < s * (1 - s) * (-F + s * R) :=
    mul_pos (mul_pos hs_pos (by linarith)) hbracket_pos
  change _ = s * (1 - s) * (-F + s * R) at hexcess
  linarith

/-- For every `x ∈ (0, 1/16) ∪ (15/16, 1)`, `transpositionEdge x` is not a permanental star. -/
public theorem transpositionEdge_not_star_of_outer {x : ℝ}
    (hx : (0 < x ∧ x < 1 / 16) ∨ (15 / 16 < x ∧ x < 1)) :
    ¬ IsPermanentalStar (transpositionEdge x) := by
  rcases hx with ⟨hx0, hx16⟩ | ⟨hx15, hx1⟩
  · rw [← isPermanentalStar_transpositionEdge_one_sub x]
    exact transpositionEdge_not_star_of_sub_mem_Ioo hx0 hx16
  · have heq : x = 1 - (1 - x) := by ring
    rw [heq]
    exact transpositionEdge_not_star_of_sub_mem_Ioo (by linarith) (by linarith)

/-! ### Disproof of direct-sum closure in every order `n ≥ 3` -/

private lemma finSumFinEquiv_symm_of_lt {m k : ℕ} (u : Fin (m + k)) (hu : u.1 < m) :
    finSumFinEquiv.symm u = Sum.inl ⟨u.1, hu⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext; simp [finSumFinEquiv]

private lemma finSumFinEquiv_symm_of_ge {m k : ℕ} (u : Fin (m + k)) (hu : ¬ u.1 < m) :
    finSumFinEquiv.symm u = Sum.inr ⟨u.1 - m, by omega⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext; simp [finSumFinEquiv]; omega

/-- Helper equivalence identifying `(2 + (1 + k))` with `((2 + 1) + k)` on `Fin`. -/
private lemma blockDiag_assoc_one {k : ℕ} (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiag A (1 : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ)).reindex
      (finCongr (by omega : 2 + (1 + k) = 3 + k))
      (finCongr (by omega : 2 + (1 + k) = 3 + k)) =
    blockDiag (blockDiag A (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  simp only [blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
  have hL : ∀ u v : Fin (2 + (1 + k)),
      Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ)
        (finSumFinEquiv.symm u) (finSumFinEquiv.symm v) =
      if hu : u.1 < 2 then
        if hv : v.1 < 2 then A ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0
      else
        if u.1 = v.1 then 1 else 0 := by
    intro u v
    by_cases hu : u.1 < 2
    · rw [finSumFinEquiv_symm_of_lt u hu]
      by_cases hv : v.1 < 2
      · rw [finSumFinEquiv_symm_of_lt v hv]; simp [hu, hv]
      · rw [finSumFinEquiv_symm_of_ge v hv]; simp [hu, hv]
    · rw [finSumFinEquiv_symm_of_ge u hu]
      by_cases hv : v.1 < 2
      · rw [finSumFinEquiv_symm_of_lt v hv]
        have hne : u.1 ≠ v.1 := by omega
        simp [hu, hne]
      · rw [finSumFinEquiv_symm_of_ge v hv]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hu, ↓reduceDIte, Fin.ext_iff]
        have : u.1 - 2 = v.1 - 2 ↔ u.1 = v.1 := by omega
        simp [this]
  have hR : ∀ u v : Fin (3 + k),
      Matrix.fromBlocks
        ((Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
          ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm) 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)
        (finSumFinEquiv.symm u) (finSumFinEquiv.symm v) =
      if hu : u.1 < 2 then
        if hv : v.1 < 2 then A ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0
      else
        if u.1 = v.1 then 1 else 0 := by
    intro u v
    by_cases hu3 : u.1 < 3
    · rw [finSumFinEquiv_symm_of_lt u hu3]
      by_cases hv3 : v.1 < 3
      · rw [finSumFinEquiv_symm_of_lt v hv3]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply]
        let u3 : Fin (2 + 1) := ⟨u.1, hu3⟩
        let v3 : Fin (2 + 1) := ⟨v.1, hv3⟩
        change Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (finSumFinEquiv.symm u3) (finSumFinEquiv.symm v3) = _
        by_cases hu2 : u.1 < 2
        · rw [finSumFinEquiv_symm_of_lt u3 hu2]
          by_cases hv2 : v.1 < 2
          · rw [finSumFinEquiv_symm_of_lt v3 hv2]; simp [hu2, hv2, u3, v3]
          · rw [finSumFinEquiv_symm_of_ge v3 hv2]; simp [hu2, hv2]
        · rw [finSumFinEquiv_symm_of_ge u3 hu2]
          by_cases hv2 : v.1 < 2
          · rw [finSumFinEquiv_symm_of_lt v3 hv2]
            have hne : u.1 ≠ v.1 := by omega
            simp [hu2, hne]
          · rw [finSumFinEquiv_symm_of_ge v3 hv2]
            have heq : u.1 = v.1 := by omega
            have h0 : (⟨u3.1 - 2, by omega⟩ : Fin 1) = ⟨v3.1 - 2, by omega⟩ := Subsingleton.elim _ _
            rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            simp only [h0, hv2, heq, ↓reduceIte, ↓reduceDIte]
      · rw [finSumFinEquiv_symm_of_ge v hv3]
        by_cases hu2 : u.1 < 2
        · have hv2 : ¬ v.1 < 2 := by omega
          simp [hu2, hv2]
        · have hne : u.1 ≠ v.1 := by omega
          simp [hu2, hne]
    · rw [finSumFinEquiv_symm_of_ge u hu3]
      have hu2 : ¬ u.1 < 2 := by omega
      by_cases hv3 : v.1 < 3
      · rw [finSumFinEquiv_symm_of_lt v hv3]
        have hne : u.1 ≠ v.1 := by omega
        simp [hu2, hne]
      · rw [finSumFinEquiv_symm_of_ge v hv3]
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hu2, ↓reduceDIte, Fin.ext_iff]
        have : u.1 - 3 = v.1 - 3 ↔ u.1 = v.1 := by omega
        simp [this]
  rw [hL, hR]
  rfl

private lemma blockDiag_assoc_reindex {k m n : ℕ} (hm : 1 + k = m) (hn : 3 + k = n)
    (h2m : 2 + m = n) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ((blockDiag A (1 : Matrix (Fin m) (Fin m) ℝ)).reindex (finCongr h2m) (finCongr h2m)).reindex
      (finCongr hn).symm (finCongr hn).symm =
    blockDiag (blockDiag A (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin k) (Fin k) ℝ) := by
  subst hm
  subst hn
  rw [← blockDiag_assoc_one (k := k) A]
  ext i j
  rfl

/-- **Main Theorem (Direct-Sum Disproof)**: disproves direct-sum closure in every order `n ≥ 3`,
establishes minimality at orders `1` and `2`, proves `I_m` is a star in every order, and gives the
explicit counterexample refuting Karuppan Chetty–Maria Arulraj (1998) Theorem 2.1. -/
public theorem directSum_disproof :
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
  refine ⟨isPermanentalStar_of_order_one, isPermanentalStar_of_order_two,
    fun m ↦ isPermanentalStar_one, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨twoByTwoEdge (19 / 20), (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ),
      isPermanentalStar_of_order_two _ (twoByTwoEdge_mem_doublyStochastic (by norm_num) (by norm_num)),
      isPermanentalStar_one, ?_⟩
    set k : ℕ := n - 3
    have hnk : 3 + k = n := by omega
    have h1k : 1 + k = n - 2 := by omega
    intro hstar
    have hstar3k : IsPermanentalStar
        (blockDiag (transpositionEdge (19 / 20)) (1 : Matrix (Fin k) (Fin k) ℝ)) := by
      have hEq :
          ((blockDiag (twoByTwoEdge (19 / 20)) (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ)).reindex
            (finCongr (Nat.add_sub_of_le (Nat.le_of_succ_le hn)))
            (finCongr (Nat.add_sub_of_le (Nat.le_of_succ_le hn)))).reindex
            (finCongr hnk).symm (finCongr hnk).symm =
          blockDiag (transpositionEdge (19 / 20)) (1 : Matrix (Fin k) (Fin k) ℝ) :=
        blockDiag_assoc_reindex h1k hnk (Nat.add_sub_of_le (Nat.le_of_succ_le hn)) (twoByTwoEdge (19 / 20))
      have hre' := (isPermanentalStar_reindex_iff (finCongr hnk).symm).mpr hstar
      rwa [hEq] at hre'
    have hA_ds : blockDiag (cycleEdge (1 / 25)) (1 : Matrix (Fin k) (Fin k) ℝ) ∈
        doublyStochastic ℝ (Fin (3 + k)) :=
      blockDiag_mem_doublyStochastic (cycleEdge_mem_doublyStochastic (by norm_num) (by norm_num))
        (one_mem _)
    have hle := hstar3k.2 _ hA_ds (1 / 2) (by norm_num) (by norm_num)
    have hcomb : (1 - (1 / 2 : ℝ)) •
        blockDiag (transpositionEdge (19 / 20)) (1 : Matrix (Fin k) (Fin k) ℝ) +
        (1 / 2 : ℝ) • blockDiag (cycleEdge (1 / 25)) (1 : Matrix (Fin k) (Fin k) ℝ) =
        blockDiag ((1 / 2 : ℝ) • transpositionEdge (19 / 20) + (1 / 2 : ℝ) • cycleEdge (1 / 25))
          (1 : Matrix (Fin k) (Fin k) ℝ) := by
      have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
      rw [hhalf, ← blockDiag_smul, ← blockDiag_smul, ← blockDiag_add]
      congr 1
      ext i j; simp; ring
    rw [hcomb, permanent_blockDiag, permanent_blockDiag, permanent_blockDiag,
      Matrix.permanent_one, mul_one, mul_one, mul_one] at hle
    have hgap := witness_midpoint_excess
    linarith
  · intro hall
    have h19 : IsPermanentalStar (transpositionEdge (19 / 20)) :=
      hall (19 / 20) ⟨by norm_num, by norm_num⟩
    have hle := h19.2 (cycleEdge (1 / 25))
      (cycleEdge_mem_doublyStochastic (by norm_num) (by norm_num)) (1 / 2)
      (by norm_num) (by norm_num)
    have hgap := witness_midpoint_excess
    linarith
  · exact ⟨transpositionEdge_mem_doublyStochastic (by norm_num) (by norm_num),
      cycleEdge_mem_doublyStochastic (by norm_num) (by norm_num),
      witness_midpoint_excess⟩

end PermanentalStars
