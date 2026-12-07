module

public import PermanentalStars.ChallengeDefs
import PermanentalStars.Defs
import PermanentalStars.IdentityAndDirectSum
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Matrix

/-!
# Topological Isolation of Permutation Matrices in Every Order `n ≥ 3`

This module proves `topological_isolation`:

For every `n ≥ 3`:
1. Every permutation matrix `σ.permMatrix ℝ` is an isolated point of `starSet n`: there exists an
   open set `U ⊆ Matrix (Fin n) (Fin n) ℝ` with `σ.permMatrix ℝ ∈ U` and
   `U ∩ starSet n = {σ.permMatrix ℝ}`.
2. Consequently `starSet n` is neither preconnected nor connected, and is not star-shaped about
   any of its points (`¬ ∃ B ∈ starSet n, StarConvex ℝ B (starSet n)`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace PermanentalStars

/-! ### Polynomial expansion of `t ↦ (B + t • D).permanent` and second-order curvature -/

/-- Coefficient of `t ^ k` in the polynomial `t ↦ (B + t • D).permanent`. -/
private def permCoeff {n : ℕ} (k : ℕ) (B D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ∑ σ : Equiv.Perm (Fin n), (∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, B (σ i) i)

/-- Exact polynomial expansion `(B + t • D).permanent = ∑ k ≤ n, permCoeff k B D * t ^ k`. -/
private lemma permanent_add_smul_eq_sum {n : ℕ} (B D : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (B + t • D).permanent = ∑ k ∈ Finset.range (n + 1), permCoeff k B D * t ^ k := by
  have hexp : (B + t • D).permanent =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∑ σ : Equiv.Perm (Fin n), (∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, B (σ i) i)) * t ^ S.card := by
    unfold Matrix.permanent
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n, (B + t • D) (σ i) i =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          ((∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, B (σ i) i)) * t ^ S.card := by
      intro σ
      have hrewrite : (∏ i : Fin n, (B + t • D) (σ i) i) =
          ∏ i : Fin n, (t * D (σ i) i + B (σ i) i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [add_comm]
      rw [hrewrite, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hsdiff : Finset.univ \ S = Sᶜ := by ext x; simp
      rw [hsdiff, Finset.prod_mul_distrib, Finset.prod_const]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hexp]
  symm
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n)).powerset)
    (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
    (fun S ↦ (∑ σ : Equiv.Perm (Fin n), (∏ i ∈ S, D (σ i) i) * (∏ i ∈ Sᶜ, B (σ i) i)) * t ^ S.card)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold permCoeff
  rw [Finset.sum_mul, Finset.powersetCard_eq_filter]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_filter.mp hS).2]

private lemma permCoeff_two_neg_right {n : ℕ} (B D : Matrix (Fin n) (Fin n) ℝ) :
    permCoeff 2 B (-D) = permCoeff 2 B D := by
  unfold permCoeff
  refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
  have hneg : ∏ i ∈ S, (-D) (σ i) i = (-1 : ℝ) ^ S.card * ∏ i ∈ S, D (σ i) i := by
    have : ∀ i ∈ S, (-D) (σ i) i = (-1 : ℝ) * D (σ i) i := fun i _ ↦ by simp
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hneg, hcard]
  norm_num

private lemma continuous_permCoeff {n : ℕ} (k : ℕ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun B : Matrix (Fin n) (Fin n) ℝ ↦ permCoeff k B D) := by
  unfold permCoeff
  refine continuous_finsetSum _ fun S _ ↦ continuous_finsetSum _ fun σ _ ↦
    Continuous.mul continuous_const (continuous_finsetProd _ fun i _ ↦ ?_)
  exact (continuous_apply i).comp (continuous_apply (σ i))

/-- Negative second-order curvature along a feasible ray disqualifies `B` from being a star. -/
private lemma not_isPermanentalStar_of_permCoeff_two_neg {n : ℕ} (hn : 2 ≤ n)
    {B D : Matrix (Fin n) (Fin n) ℝ}
    (hQ : permCoeff 2 B D < 0)
    (hfeas : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → B + t • D ∈ doublyStochastic ℝ (Fin n)) :
    ¬ IsPermanentalStar B := by
  rintro ⟨_, hstar⟩
  obtain ⟨t₀, ht₀_pos, ht₀_feas⟩ := hfeas
  set C : ℝ := ∑ k ∈ Finset.range (n + 1), |permCoeff k B D|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set q : ℝ := -permCoeff 2 B D
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  set t : ℝ := min t₀ (min 1 (q / (8 * (C + 1))))
  have ht_pos : 0 < t := lt_min ht₀_pos (lt_min (by norm_num) (div_pos hq_pos (by positivity)))
  have ht_le_t0 : t ≤ t₀ := min_le_left _ _
  have ht_le_1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_q : t ≤ q / (8 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hBtD_ds : B + t • D ∈ doublyStochastic ℝ (Fin n) := ht₀_feas t ht_pos.le ht_le_t0
  have hle := hstar (B + t • D) hBtD_ds (1 / 2) (by norm_num) (by norm_num)
  have hmid : (1 - (1 / 2 : ℝ)) • B + (1 / 2 : ℝ) • (B + t • D) = B + (t / 2) • D := by
    ext i j; simp; ring
  rw [hmid] at hle
  have hexcess : (B + (t / 2) • D).permanent -
      ((1 - (1 / 2 : ℝ)) * B.permanent + (1 / 2 : ℝ) * (B + t • D).permanent) =
      ∑ k ∈ Finset.range (n + 1),
        permCoeff k B D * ((t / 2) ^ k - (1 / 2 : ℝ) * (0 : ℝ) ^ k - (1 / 2 : ℝ) * t ^ k) := by
    have h1 := permanent_add_smul_eq_sum B D (t / 2)
    have h2 : B.permanent = ∑ k ∈ Finset.range (n + 1), permCoeff k B D * (0 : ℝ) ^ k := by
      simpa using permanent_add_smul_eq_sum B D 0
    have h3 := permanent_add_smul_eq_sum B D t
    rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hterm_ge : ∀ k ∈ Finset.range (n + 1),
      (if k = 2 then (q / 4) * t ^ 2 else -(|permCoeff k B D| * t ^ 3)) ≤
      permCoeff k B D * ((t / 2) ^ k - (1 / 2 : ℝ) * (0 : ℝ) ^ k - (1 / 2 : ℝ) * t ^ k) := by
    intro k _
    match k with
    | 0 =>
      simp only [OfNat.zero_ne_ofNat, ↓reduceIte, pow_zero]
      have : (1 : ℝ) - 1 / 2 * 1 - 1 / 2 * 1 = 0 := by norm_num
      rw [this, mul_zero]
      have : 0 ≤ |permCoeff 0 B D| * t ^ 3 := by positivity
      linarith
    | 1 =>
      have hne1 : (1 : ℕ) ≠ 2 := by omega
      simp only [hne1, ↓reduceIte, pow_one]
      have : t / 2 - 1 / 2 * 0 - 1 / 2 * t = 0 := by ring
      rw [this, mul_zero]
      have : 0 ≤ |permCoeff 1 B D| * t ^ 3 := by positivity
      linarith
    | 2 =>
      simp only [↓reduceIte]
      have heq2 : permCoeff 2 B D * ((t / 2) ^ 2 - (1 / 2 : ℝ) * (0 : ℝ) ^ 2 - (1 / 2 : ℝ) * t ^ 2) =
          (q / 4) * t ^ 2 := by dsimp only [q]; ring
      rw [heq2]
    | k' + 3 =>
      have hne3 : k' + 3 ≠ 2 := by omega
      simp only [hne3, ↓reduceIte, zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
      have hpow_le : t ^ (k' + 3) ≤ t ^ 3 := by
        rw [pow_add]
        have h1 : t ^ k' ≤ 1 := pow_le_one₀ ht_pos.le ht_le_1
        nlinarith [pow_nonneg ht_pos.le 3]
      have hdiff_abs : |(t / 2) ^ (k' + 3) - (1 / 2 : ℝ) * t ^ (k' + 3)| ≤ t ^ 3 := by
        have hhalf_le : (t / 2) ^ (k' + 3) ≤ (1 / 2 : ℝ) * t ^ (k' + 3) := by
          rw [div_pow]
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k' + 3) := by
            have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k' + 3) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            simpa using this
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (k' + 3) := by positivity
          rw [div_le_iff₀ hpos]
          nlinarith [pow_nonneg ht_pos.le (k' + 3)]
        have hnn : 0 ≤ (t / 2) ^ (k' + 3) := by positivity
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hmul_abs : |permCoeff (k' + 3) B D * ((t / 2) ^ (k' + 3) - (1 / 2 : ℝ) * t ^ (k' + 3))| ≤
          |permCoeff (k' + 3) B D| * t ^ 3 := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg _)
      linarith [neg_abs_le (permCoeff (k' + 3) B D * ((t / 2) ^ (k' + 3) - (1 / 2 : ℝ) * t ^ (k' + 3)))]
  have hsum_ge :
      (q / 4) * t ^ 2 - C * t ^ 3 ≤
      ∑ k ∈ Finset.range (n + 1),
        permCoeff k B D * ((t / 2) ^ k - (1 / 2 : ℝ) * (0 : ℝ) ^ k - (1 / 2 : ℝ) * t ^ k) := by
    have h1 := Finset.sum_le_sum hterm_ge
    have h2mem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        (if k = 2 then (q / 4) * t ^ 2 else -(|permCoeff k B D| * t ^ 3)) =
        (q / 4) * t ^ 2 - (∑ k ∈ (Finset.range (n + 1)).erase 2, |permCoeff k B D|) * t ^ 3 := by
      rw [← Finset.add_sum_erase _ _ h2mem]
      simp only [↓reduceIte]
      have her : ∑ k ∈ (Finset.range (n + 1)).erase 2,
          (if k = 2 then (q / 4) * t ^ 2 else -(|permCoeff k B D| * t ^ 3)) =
          ∑ k ∈ (Finset.range (n + 1)).erase 2, -(|permCoeff k B D| * t ^ 3) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
      rw [her, Finset.sum_neg_distrib, ← Finset.sum_mul]
      ring
    have hC_ge : ∑ k ∈ (Finset.range (n + 1)).erase 2, |permCoeff k B D| ≤ C :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _
    have hstep : (q / 4) * t ^ 2 - C * t ^ 3 ≤
        (q / 4) * t ^ 2 - (∑ k ∈ (Finset.range (n + 1)).erase 2, |permCoeff k B D|) * t ^ 3 := by
      have : (∑ k ∈ (Finset.range (n + 1)).erase 2, |permCoeff k B D|) * t ^ 3 ≤ C * t ^ 3 :=
        mul_le_mul_of_nonneg_right hC_ge (by positivity)
      linarith
    linarith
  have htC : C * t ≤ q / 8 := by
    have h1 : C * t ≤ C * (q / (8 * (C + 1))) := mul_le_mul_of_nonneg_left ht_le_q hC_nn
    have h2 : C * (q / (8 * (C + 1))) ≤ q / 8 := by
      have hpos : 0 < 8 * (C + 1) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
      nlinarith only [hC_nn, hq_pos]
    exact h1.trans h2
  have hpos_gap : 0 < (q / 4) * t ^ 2 - C * t ^ 3 := by
    have hfac : (q / 4) * t ^ 2 - C * t ^ 3 = t ^ 2 * (q / 4 - C * t) := by ring
    rw [hfac]
    exact mul_pos (sq_pos_of_pos ht_pos) (by linarith)
  linarith

/-! ### Exact curvature at the identity `I_n` -/

/-- Double-counting identity for symmetric functions on unordered pairs in `Fin n`. -/
private lemma two_mul_sum_powersetCard_two {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    2 * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      (if h : ∃ i j, i ≠ j ∧ S = {i, j} then f h.choose h.choose_spec.choose else 0) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j := by
  classical
  let P : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≠ p.2
  have hR : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j = ∑ p ∈ P, f p.1 p.2 := by
    symm
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [ne_comm]
  rw [hR]
  let mkPair : Fin n × Fin n → Finset (Fin n) := fun p ↦ {p.1, p.2}
  have hmaps : ∀ p ∈ P, mkPair p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hex : ∃ i j : Fin n, i ≠ j ∧ ({a, b} : Finset (Fin n)) = {i, j} := ⟨a, b, hab, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hf_eq : f hex.choose hex.choose_spec.choose = f a b := by
    have hxy_ne : hex.choose ≠ hex.choose_spec.choose := hex.choose_spec.choose_spec.1
    have hxy_eq : ({a, b} : Finset (Fin n)) = {hex.choose, hex.choose_spec.choose} :=
      hex.choose_spec.choose_spec.2
    have hx_mem : hex.choose ∈ ({a, b} : Finset (Fin n)) :=
      (Finset.ext_iff.mp hxy_eq _).mpr (Finset.mem_insert_self _ _)
    have hy_mem : hex.choose_spec.choose ∈ ({a, b} : Finset (Fin n)) :=
      (Finset.ext_iff.mp hxy_eq _).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
    rcases hx_mem with hx | hx <;> rcases hy_mem with hy | hy
    · exact (hxy_ne (hx.trans hy.symm)).elim
    · exact congrArg₂ f hx hy
    · exact (congrArg₂ f hx hy).trans (hf b a)
    · exact (hxy_ne (hx.trans hy.symm)).elim
  rw [hf_eq]
  have hfib_eq : P.filter (fun p ↦ mkPair p = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [P, mkPair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hset⟩
      have hx : x ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
      have hy : y ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, rfl⟩
      · exact ⟨hab.symm, Finset.pair_comm _ _⟩
  rw [hfib_eq]
  have hpair_ne : ((a, b) : Fin n × Fin n) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
  rw [Finset.sum_pair hpair_ne, hf b a]
  ring

/-- Exact second-order curvature at the identity matrix `I_n`:
`2 * permCoeff 2 1 D = ∑ i, ∑ j ≠ i, (D i i * D j j + D i j * D j i)`. -/
private lemma two_mul_permCoeff_two_one {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    2 * permCoeff 2 (1 : Matrix (Fin n) (Fin n) ℝ) D =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (D i i * D j j + D i j * D j i) := by
  classical
  let f : Fin n → Fin n → ℝ := fun i j ↦ D i i * D j j + D i j * D j i
  have hf : ∀ i j, f i j = f j i := fun i j ↦ by dsimp only [f]; ring
  rw [← two_mul_sum_powersetCard_two f hf]
  congr 1
  unfold permCoeff
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hex : ∃ i j : Fin n, i ≠ j ∧ ({a, b} : Finset (Fin n)) = {i, j} := ⟨a, b, hab, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hf_eq : f hex.choose hex.choose_spec.choose = f a b := by
    have hxy_ne : hex.choose ≠ hex.choose_spec.choose := hex.choose_spec.choose_spec.1
    have hxy_eq : ({a, b} : Finset (Fin n)) = {hex.choose, hex.choose_spec.choose} :=
      hex.choose_spec.choose_spec.2
    have hx_mem : hex.choose ∈ ({a, b} : Finset (Fin n)) :=
      (Finset.ext_iff.mp hxy_eq _).mpr (Finset.mem_insert_self _ _)
    have hy_mem : hex.choose_spec.choose ∈ ({a, b} : Finset (Fin n)) :=
      (Finset.ext_iff.mp hxy_eq _).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
    rcases hx_mem with hx | hx <;> rcases hy_mem with hy | hy
    · exact (hxy_ne (hx.trans hy.symm)).elim
    · exact congrArg₂ f hx hy
    · exact (congrArg₂ f hx hy).trans (hf b a)
    · exact (hxy_ne (hx.trans hy.symm)).elim
  rw [hf_eq]
  -- Only `1` and `Equiv.swap a b` fix every element outside `{a, b}`
  have hsub : ∑ σ : Equiv.Perm (Fin n),
      (∏ i ∈ ({a, b} : Finset (Fin n)), D (σ i) i) *
      (∏ i ∈ ({a, b} : Finset (Fin n))ᶜ, (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) =
      ∑ σ ∈ ({1, Equiv.swap a b} : Finset (Equiv.Perm (Fin n))),
      (∏ i ∈ ({a, b} : Finset (Fin n)), D (σ i) i) *
      (∏ i ∈ ({a, b} : Finset (Fin n))ᶜ, (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    suffices h0 : ∏ i ∈ ({a, b} : Finset (Fin n))ᶜ, (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i = 0 by
      rw [h0, mul_zero]
    by_contra hne0
    have hfix : ∀ i ∈ ({a, b} : Finset (Fin n))ᶜ, σ i = i := by
      intro i hi
      by_contra hne
      apply hne0
      exact Finset.prod_eq_zero hi (by simp [hne])
    have hσa : σ a = a ∨ σ a = b := by
      by_contra hnotab
      push Not at hnotab
      have hmem : σ a ∈ ({a, b} : Finset (Fin n))ᶜ := by simp [hnotab.1, hnotab.2]
      have := hfix (σ a) hmem
      have ha_eq : a = σ a := σ.injective this.symm
      exact hnotab.1 ha_eq.symm
    rcases hσa with ha | ha
    · have hb : σ b = b := by
        by_contra hneb
        have hnea : σ b ≠ a := fun h ↦ hab (σ.injective (ha.trans h.symm))
        have hmem : σ b ∈ ({a, b} : Finset (Fin n))ᶜ := by simp [hnea, hneb]
        exact hneb (σ.injective (hfix (σ b) hmem).symm).symm
      apply hnot.1
      ext x
      by_cases hxa : x = a
      · simp [hxa, ha]
      · by_cases hxb : x = b
        · simp [hxb, hb]
        · rw [hfix x (by simp [hxa, hxb])]; rfl
    · have hb : σ b = a := by
        by_contra hnea
        have hneb : σ b ≠ b := fun h ↦ hab (σ.injective (ha.trans h.symm))
        have hmem : σ b ∈ ({a, b} : Finset (Fin n))ᶜ := by simp [hnea, hneb]
        exact hneb (σ.injective (hfix (σ b) hmem).symm).symm
      apply hnot.2
      ext x
      by_cases hxa : x = a
      · simp [hxa, ha]
      · by_cases hxb : x = b
        · simp [hxb, hb]
        · rw [hfix x (by simp [hxa, hxb]), Equiv.swap_apply_of_ne_of_ne hxa hxb]
  rw [hsub]
  have h1ne : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap a b := fun h ↦ by
    have := congrFun (congrArg DFunLike.coe h) a
    simp [hab] at this
  rw [Finset.sum_pair h1ne]
  have hprod1 : ∏ i ∈ ({a, b} : Finset (Fin n))ᶜ, (1 : Matrix (Fin n) (Fin n) ℝ) ((1 : Equiv.Perm (Fin n)) i) i = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [Matrix.one_apply]
  have hprod2 : ∏ i ∈ ({a, b} : Finset (Fin n))ᶜ, (1 : Matrix (Fin n) (Fin n) ℝ) ((Equiv.swap a b) i) i = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [Matrix.one_apply, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
  rw [hprod1, hprod2, mul_one, mul_one, Finset.prod_pair hab, Finset.prod_pair hab]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, f]
  ring

/-! ### Cycle-transposition perturbation direction and exact negative curvature -/

/-- Cyclic shift `m ↦ (m + 1) mod k` on `Fin k`. -/
private def finShift (k : ℕ) (hk : 0 < k) : Equiv.Perm (Fin k) where
  toFun m := ⟨(m.1 + 1) % k, Nat.mod_lt _ hk⟩
  invFun m := ⟨(m.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩
  left_inv m := by
    ext
    simp only [Nat.mod_add_mod]
    have : m.1 + 1 + (k - 1) = m.1 + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
  right_inv m := by
    ext
    simp only [Nat.mod_add_mod]
    have : m.1 + (k - 1) + 1 = m.1 + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]

private lemma finShift_val (k : ℕ) (hk : 0 < k) (m : Fin k) :
    (finShift k hk m).1 = (m.1 + 1) % k := rfl

private lemma finShift_ne_self {k : ℕ} (hk : 2 ≤ k) (m : Fin k) :
    finShift k (by omega) m ≠ m := by
  intro h
  have hv : (m.1 + 1) % k = m.1 := by simpa only [finShift_val] using congrArg Fin.val h
  by_cases hlt : m.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hm : m.1 + 1 = k := by omega
    rw [hm, Nat.mod_self] at hv; omega

private lemma finShift_sq_ne_self {k : ℕ} (hk : 3 ≤ k) (m : Fin k) :
    finShift k (by omega) (finShift k (by omega) m) ≠ m := by
  intro h
  have hv : ((m.1 + 1) % k + 1) % k = m.1 := by
    simpa only [finShift_val] using congrArg Fin.val h
  rw [Nat.mod_add_mod] at hv
  by_cases hlt : m.1 + 2 < k
  · rw [show m.1 + 1 + 1 = m.1 + 2 by omega, Nat.mod_eq_of_lt hlt] at hv; omega
  · have hmod : (m.1 + 1 + 1) % k = m.1 + 2 - k := by
      calc (m.1 + 1 + 1) % k = ((m.1 + 2 - k) + k) % k := by congr 1; omega
        _ = (m.1 + 2 - k) % k := Nat.add_mod_right _ _
        _ = m.1 + 2 - k := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv; omega

/-- Directed `k`-cycle permutation on `Fin n` induced by an injective tuple `γ : Fin k → Fin n`. -/
private noncomputable def cyclePerm {n k : ℕ} (hk : 0 < k) (γ : Fin k → Fin n)
    (hγ : Function.Injective γ) : Equiv.Perm (Fin n) := by
  classical
  exact
    { toFun := fun x ↦ if h : ∃ m : Fin k, γ m = x then γ (finShift k hk h.choose) else x
      invFun := fun x ↦ if h : ∃ m : Fin k, γ m = x then γ ((finShift k hk).symm h.choose) else x
      left_inv := fun x ↦ by
        dsimp only
        by_cases h : ∃ m : Fin k, γ m = x
        · simp only [h, ↓reduceDIte]
          have h' : ∃ m : Fin k, γ m = γ (finShift k hk h.choose) := ⟨finShift k hk h.choose, rfl⟩
          simp only [h', ↓reduceDIte]
          have hch : h'.choose = finShift k hk h.choose := hγ h'.choose_spec
          rw [hch, Equiv.symm_apply_apply, h.choose_spec]
        · simp only [h, ↓reduceDIte]
      right_inv := fun x ↦ by
        dsimp only
        by_cases h : ∃ m : Fin k, γ m = x
        · simp only [h, ↓reduceDIte]
          have h' : ∃ m : Fin k, γ m = γ ((finShift k hk).symm h.choose) :=
            ⟨(finShift k hk).symm h.choose, rfl⟩
          simp only [h', ↓reduceDIte]
          have hch : h'.choose = (finShift k hk).symm h.choose := hγ h'.choose_spec
          rw [hch, Equiv.apply_symm_apply, h.choose_spec]
        · simp only [h, ↓reduceDIte] }

private lemma cyclePerm_apply_mem {n k : ℕ} (hk : 0 < k) {γ : Fin k → Fin n}
    (hγ : Function.Injective γ) (m : Fin k) :
    cyclePerm hk γ hγ (γ m) = γ (finShift k hk m) := by
  classical
  unfold cyclePerm
  simp only [Equiv.coe_fn_mk]
  have h : ∃ r : Fin k, γ r = γ m := ⟨m, rfl⟩
  simp only [h, ↓reduceDIte]
  congr 1
  exact congrArg (finShift k hk) (hγ h.choose_spec)

private lemma cyclePerm_apply_not_mem {n k : ℕ} (hk : 0 < k) {γ : Fin k → Fin n}
    (hγ : Function.Injective γ) {x : Fin n} (hx : ∀ m : Fin k, γ m ≠ x) :
    cyclePerm hk γ hγ x = x := by
  classical
  unfold cyclePerm
  simp only [Equiv.coe_fn_mk]
  have h : ¬ ∃ m : Fin k, γ m = x := fun ⟨m, hm⟩ ↦ hx m hm
  simp only [h, ↓reduceDIte]

/-- Tangent perturbation `D = (P_{swap(γ 0, γ 1)} - I) - a (P_{cycle(γ)} - I)` with
`a = (2k - 1) / (k(k - 1))`. -/
private noncomputable def cycleDir {n k : ℕ} (hk : 3 ≤ k) (γ : Fin k → Fin n)
    (hγ : Function.Injective γ) : Matrix (Fin n) (Fin n) ℝ :=
  let a : ℝ := (2 * (k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1))
  let T : Matrix (Fin n) (Fin n) ℝ :=
    (Equiv.swap (γ ⟨0, by omega⟩) (γ ⟨1, by omega⟩)).permMatrix ℝ - 1
  let C : Matrix (Fin n) (Fin n) ℝ := (cyclePerm (by omega) γ hγ).permMatrix ℝ - 1
  T - a • C

private lemma cycleDir_row_sum {n k : ℕ} (hk : 3 ≤ k) (γ : Fin k → Fin n)
    (hγ : Function.Injective γ) (i : Fin n) :
    ∑ j : Fin n, cycleDir hk γ hγ i j = 0 := by
  unfold cycleDir
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [sum_row_of_mem_doublyStochastic (permMatrix_mem_doublyStochastic (R := ℝ)),
    sum_row_of_mem_doublyStochastic (permMatrix_mem_doublyStochastic (R := ℝ)),
    sum_row_of_mem_doublyStochastic (one_mem (doublyStochastic ℝ (Fin n)))]
  ring

private lemma cycleDir_col_sum {n k : ℕ} (hk : 3 ≤ k) (γ : Fin k → Fin n)
    (hγ : Function.Injective γ) (j : Fin n) :
    ∑ i : Fin n, cycleDir hk γ hγ i j = 0 := by
  unfold cycleDir
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [sum_col_of_mem_doublyStochastic (permMatrix_mem_doublyStochastic (R := ℝ)),
    sum_col_of_mem_doublyStochastic (permMatrix_mem_doublyStochastic (R := ℝ)),
    sum_col_of_mem_doublyStochastic (one_mem (doublyStochastic ℝ (Fin n)))]
  ring

private lemma cycleDir_entry_zero_of_not_mem_left {n k : ℕ} (hk : 3 ≤ k) {γ : Fin k → Fin n}
    (hγ : Function.Injective γ) {i : Fin n} (hi : ∀ m : Fin k, γ m ≠ i) (j : Fin n) :
    cycleDir hk γ hγ i j = 0 := by
  unfold cycleDir
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply, Matrix.one_apply,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm (hi ⟨0, by omega⟩)) (Ne.symm (hi ⟨1, by omega⟩)),
    cyclePerm_apply_not_mem (by omega) hγ hi]
  ring

private lemma cycleDir_entry_zero_of_not_mem_right {n k : ℕ} (hk : 3 ≤ k) {γ : Fin k → Fin n}
    (hγ : Function.Injective γ) (i : Fin n) {j : Fin n} (hj : ∀ m : Fin k, γ m ≠ j) :
    cycleDir hk γ hγ i j = 0 := by
  by_cases hi : ∃ m : Fin k, γ m = i
  · obtain ⟨m, rfl⟩ := hi
    unfold cycleDir
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply, Matrix.one_apply,
      cyclePerm_apply_mem (by omega) hγ m]
    have h1 : γ m ≠ j := hj m
    have h2 : γ (finShift k (by omega) m) ≠ j := hj _
    have h3 : Equiv.swap (γ ⟨0, by omega⟩) (γ ⟨1, by omega⟩) (γ m) ≠ j := by
      by_cases hm0 : m = ⟨0, by omega⟩
      · subst hm0; rw [Equiv.swap_apply_left]; exact hj ⟨1, by omega⟩
      · by_cases hm1 : m = ⟨1, by omega⟩
        · subst hm1; rw [Equiv.swap_apply_right]; exact hj ⟨0, by omega⟩
        · rw [Equiv.swap_apply_of_ne_of_ne (hγ.ne hm0) (hγ.ne hm1)]; exact hj m
    simp [h1, h2, h3]
  · push Not at hi
    exact cycleDir_entry_zero_of_not_mem_left hk hγ hi j

/-- Exact negative second-order curvature at `I_n` for `cycleDir`:
`permCoeff 2 1 (cycleDir hk γ hγ) = -1 / (2 k (k - 1)) < 0`. -/
private lemma permCoeff_two_one_cycleDir_neg {n k : ℕ} (hk : 3 ≤ k) (γ : Fin k → Fin n)
    (hγ : Function.Injective γ) :
    permCoeff 2 (1 : Matrix (Fin n) (Fin n) ℝ) (cycleDir hk γ hγ) < 0 := by
  set D := cycleDir hk γ hγ
  set a : ℝ := (2 * (k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1))
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2mul := two_mul_permCoeff_two_one D
  -- Restrict the double sum to `Set.range γ`
  have hrestrict :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (D i i * D j j + D i j * D j i) =
      ∑ p : Fin k, ∑ q ∈ Finset.univ.erase p,
        (D (γ p) (γ p) * D (γ q) (γ q) + D (γ p) (γ q) * D (γ q) (γ p)) := by
    let img : Finset (Fin n) := Finset.univ.image γ
    have houter : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (D i i * D j j + D i j * D j i) =
        ∑ i ∈ img, ∑ j ∈ img.erase i, (D i i * D j j + D i j * D j i) := by
      have h1 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (D i i * D j j + D i j * D j i) =
          ∑ i ∈ img, ∑ j ∈ Finset.univ.erase i, (D i i * D j j + D i j * D j i) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ∀ m : Fin k, γ m ≠ i := fun m hm ↦
          hi (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp only [D]
        rw [cycleDir_entry_zero_of_not_mem_left hk hγ hnot i,
          cycleDir_entry_zero_of_not_mem_left hk hγ hnot j]
        ring
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _)) fun j hj hnotj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hnot : ∀ m : Fin k, γ m ≠ j := fun m hm ↦
        hnotj (Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩⟩)
      dsimp only [D]
      rw [cycleDir_entry_zero_of_not_mem_left hk hγ hnot j,
        cycleDir_entry_zero_of_not_mem_right hk hγ i hnot]
      ring
    rw [houter]
    rw [Finset.sum_image (fun p _ q _ h ↦ hγ h)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have her : img.erase (γ p) = (Finset.univ.erase p).image γ := by
      ext x
      simp only [img, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨hne, q, rfl⟩
        exact ⟨q, fun h ↦ hne (congrArg γ h), rfl⟩
      · rintro ⟨q, hne, rfl⟩
        exact ⟨hγ.ne hne, q, rfl⟩
    rw [her, Finset.sum_image (fun x _ y _ h ↦ hγ h)]
  -- Compute diagonal values D (γ p) (γ p)
  let p0 : Fin k := ⟨0, by omega⟩
  let p1 : Fin k := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
  have hdiag : ∀ p : Fin k, D (γ p) (γ p) = if p = p0 ∨ p = p1 then a - 1 else a := by
    intro p
    dsimp only [D, cycleDir]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply, Matrix.one_apply,
      ↓reduceIte, cyclePerm_apply_mem (by omega) hγ p]
    have hshift_ne : γ (finShift k (by omega) p) ≠ γ p :=
      hγ.ne (finShift_ne_self (by omega) p)
    simp only [hshift_ne, ↓reduceIte]
    by_cases hp : p = p0 ∨ p = p1
    · simp only [hp, ↓reduceIte]
      rcases hp with rfl | rfl
      · rw [Equiv.swap_apply_left]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (hγ h) hp01.symm]
        dsimp only [a]; ring
      · rw [Equiv.swap_apply_right]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (hγ h) hp01]
        dsimp only [a]; ring
    · simp only [hp, ↓reduceIte]
      push Not at hp
      rw [Equiv.swap_apply_of_ne_of_ne (hγ.ne hp.1) (hγ.ne hp.2)]
      simp only [↓reduceIte]
      dsimp only [a]; ring
  -- Split into diagonal-product sum and off-diagonal-product sum
  have hsplit :
      ∑ p : Fin k, ∑ q ∈ Finset.univ.erase p,
        (D (γ p) (γ p) * D (γ q) (γ q) + D (γ p) (γ q) * D (γ q) (γ p)) =
      (∑ p : Fin k, ∑ q ∈ Finset.univ.erase p, D (γ p) (γ p) * D (γ q) (γ q)) +
      (∑ p : Fin k, ∑ q ∈ Finset.univ.erase p, D (γ p) (γ q) * D (γ q) (γ p)) := by
    simp_rw [Finset.sum_add_distrib]
  -- Evaluate diagonal-product sum via `(∑ d)^2 - ∑ d^2`
  have hdiag_sum :
      ∑ p : Fin k, ∑ q ∈ Finset.univ.erase p, D (γ p) (γ p) * D (γ q) (γ q) =
      (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 - 4 * ((k : ℝ) - 1) * a + 2 := by
    have hsq : ∑ p : Fin k, ∑ q ∈ Finset.univ.erase p, D (γ p) (γ p) * D (γ q) (γ q) =
        (∑ p : Fin k, D (γ p) (γ p)) ^ 2 - ∑ p : Fin k, (D (γ p) (γ p)) ^ 2 := by
      have h1 : ∀ p : Fin k, ∑ q ∈ Finset.univ.erase p, D (γ p) (γ p) * D (γ q) (γ q) =
          D (γ p) (γ p) * (∑ q : Fin k, D (γ q) (γ q)) - (D (γ p) (γ p)) ^ 2 := by
        intro p
        rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
    rw [hsq]
    have hsum1 : ∑ p : Fin k, D (γ p) (γ p) = (k : ℝ) * a - 2 := by
      have hterm : ∀ p : Fin k, D (γ p) (γ p) = a - if p = p0 ∨ p = p1 then 1 else 0 := fun p ↦ by
        rw [hdiag p]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hind : ∑ p : Fin k, (if p = p0 ∨ p = p1 then (1 : ℝ) else 0) = 2 := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun p : Fin k ↦ p = p0 ∨ p = p1) = {p0, p1} := by
          ext p; simp
        rw [hfilt, Finset.sum_pair hp01]; norm_num
      rw [hind]
    have hsum2 : ∑ p : Fin k, (D (γ p) (γ p)) ^ 2 = (k : ℝ) * a ^ 2 - 4 * a + 2 := by
      have hterm : ∀ p : Fin k, (D (γ p) (γ p)) ^ 2 =
          a ^ 2 + if p = p0 ∨ p = p1 then (1 - 2 * a) else 0 := fun p ↦ by
        rw [hdiag p]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hind : ∑ p : Fin k, (if p = p0 ∨ p = p1 then (1 - 2 * a) else 0) = 2 * (1 - 2 * a) := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun p : Fin k ↦ p = p0 ∨ p = p1) = {p0, p1} := by
          ext p; simp
        rw [hfilt, Finset.sum_pair hp01]; ring
      rw [hind]; ring
    rw [hsum1, hsum2]; ring
  -- Evaluate off-diagonal-product sum: only `(p0, p1)` and `(p1, p0)` contribute
  have hoff_entry : ∀ p q : Fin k, p ≠ q →
      D (γ p) (γ q) =
        (if (p = p0 ∧ q = p1) ∨ (p = p1 ∧ q = p0) then 1 else 0) -
        a * (if finShift k (by omega) p = q then 1 else 0) := by
    intro p q hpq
    dsimp only [D, cycleDir]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply, Matrix.one_apply,
      cyclePerm_apply_mem (by omega) hγ p, hγ.ne hpq, ↓reduceIte, sub_zero]
    have hsh : (γ (finShift k (by omega) p) = γ q) ↔ finShift k (by omega) p = q := hγ.eq_iff
    have hsw : (Equiv.swap (γ ⟨0, by omega⟩) (γ ⟨1, by omega⟩) (γ p) = γ q) ↔
        (p = p0 ∧ q = p1) ∨ (p = p1 ∧ q = p0) := by
      change (Equiv.swap (γ p0) (γ p1) (γ p) = γ q) ↔ _
      by_cases hp0 : p = p0
      · subst hp0
        rw [Equiv.swap_apply_left, hγ.eq_iff]
        constructor
        · intro h; exact Or.inl ⟨rfl, h.symm⟩
        · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
          · rfl
          · exact (hp01 h).elim
      · by_cases hp1 : p = p1
        · subst hp1
          rw [Equiv.swap_apply_right, hγ.eq_iff]
          constructor
          · intro h; exact Or.inr ⟨rfl, h.symm⟩
          · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
            · exact (hp01 h.symm).elim
            · rfl
        · rw [Equiv.swap_apply_of_ne_of_ne (hγ.ne hp0) (hγ.ne hp1), hγ.eq_iff]
          simp [hpq, hp0, hp1]
    simp only [hsh, hsw]
    dsimp only [a]
  have hshift0 : finShift k (by omega) p0 = p1 := by
    ext; rw [finShift_val]; dsimp only [p0, p1]; rw [Nat.mod_eq_of_lt (by omega)]
  have hshift1 : finShift k (by omega) p1 ≠ p0 := by
    intro h
    have hsq : finShift k (by omega) (finShift k (by omega) p0) = p0 := by rw [hshift0, h]
    exact finShift_sq_ne_self hk p0 hsq
  have hoff_prod : ∀ p : Fin k, ∀ q ∈ Finset.univ.erase p,
      D (γ p) (γ q) * D (γ q) (γ p) =
      if (p = p0 ∧ q = p1) ∨ (p = p1 ∧ q = p0) then 1 - a else 0 := by
    intro p q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hpq : p ≠ q := hqp.symm
    rw [hoff_entry p q hpq, hoff_entry q p hqp]
    by_cases h01 : (p = p0 ∧ q = p1) ∨ (p = p1 ∧ q = p0)
    · have h01' : (q = p0 ∧ p = p1) ∨ (q = p1 ∧ p = p0) := by tauto
      simp only [h01, h01', ↓reduceIte]
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [hshift0, hshift1, ↓reduceIte]; ring
      · simp only [hshift0, hshift1, ↓reduceIte]; ring
    · have h01' : ¬ ((q = p0 ∧ p = p1) ∨ (q = p1 ∧ p = p0)) := by tauto
      simp only [h01, h01', ↓reduceIte]
      by_cases hsh1 : finShift k (by omega) p = q
      · have hsh2 : finShift k (by omega) q ≠ p := fun h ↦
          finShift_sq_ne_self hk p (by rw [hsh1, h])
        simp only [hsh1, hsh2, ↓reduceIte]; ring
      · simp only [hsh1, ↓reduceIte]; ring
  have hoff_sum :
      ∑ p : Fin k, ∑ q ∈ Finset.univ.erase p, D (γ p) (γ q) * D (γ q) (γ p) = 2 * (1 - a) := by
    have hinner : ∀ p : Fin k,
        ∑ q ∈ Finset.univ.erase p, D (γ p) (γ q) * D (γ q) (γ p) =
        if p = p0 ∨ p = p1 then 1 - a else 0 := by
      intro p
      rw [Finset.sum_congr rfl (hoff_prod p)]
      by_cases hp0 : p = p0
      · subst hp0
        simp only [true_or, ↓reduceIte]
        rw [Finset.sum_eq_single p1]
        · simp
        · intro q _ hq1
          exact ite_eq_right_iff.mpr fun h ↦ by
            rcases h with ⟨_, rfl⟩ | ⟨h, _⟩
            · exact (hq1 rfl).elim
            · exact (hp01 h).elim
        · intro h; exact (h (Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ _⟩)).elim
      · by_cases hp1 : p = p1
        · subst hp1
          simp only [or_true, ↓reduceIte]
          rw [Finset.sum_eq_single p0]
          · simp
          · intro q _ hq0
            exact ite_eq_right_iff.mpr fun h ↦ by
              rcases h with ⟨h, _⟩ | ⟨_, rfl⟩
              · exact (hp01 h.symm).elim
              · exact (hq0 rfl).elim
          · intro h; exact (h (Finset.mem_erase.mpr ⟨hp01, Finset.mem_univ _⟩)).elim
        · simp only [hp0, hp1, or_self, ↓reduceIte]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          exact ite_eq_right_iff.mpr fun h ↦ by tauto
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun p : Fin k ↦ p = p0 ∨ p = p1) = {p0, p1} := by
      ext p; simp
    rw [hfilt, Finset.sum_pair hp01]; ring
  rw [hrestrict, hsplit, hdiag_sum, hoff_sum] at h2mul
  have hval : (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 - 4 * ((k : ℝ) - 1) * a + 2 + 2 * (1 - a) =
      -1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    dsimp only [a]
    field_simp [(by linarith : (k : ℝ) ≠ 0), (by linarith : (k : ℝ) - 1 ≠ 0)]
    ring
  rw [hval] at h2mul
  have hneg : -1 / ((k : ℝ) * ((k : ℝ) - 1)) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  linarith

/-! ### Directed simple cycle extraction in `B ∈ Ω_n \ {I_n}` -/

/-- Every `B ∈ Ω_n` with `B ≠ I_n` contains a directed simple cycle of length `k ≥ 2` of strictly
positive off-diagonal entries. -/
private lemma exists_pos_directed_cycle {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin n)) (hne : B ≠ 1) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (γ : Fin k → Fin n),
      Function.Injective γ ∧
      ∀ m : Fin k, 0 < B (γ m) (γ (finShift k (by omega) m)) := by
  classical
  -- Step 1: find some positive off-diagonal entry
  have hoff_ex : ∃ u v : Fin n, u ≠ v ∧ 0 < B u v := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    by_cases hij : i = j
    · subst hij
      have hr := sum_row_of_mem_doublyStochastic hB i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hr
      have hzero : ∑ k ∈ Finset.univ.erase i, B i k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ le_antisymm (hall i k (Finset.mem_erase.mp hk).1.symm)
          (nonneg_of_mem_doublyStochastic hB)
      simp only [Matrix.one_apply_eq]
      linarith
    · simp only [Matrix.one_apply_ne hij]
      exact le_antisymm (hall i j hij) (nonneg_of_mem_doublyStochastic hB)
  obtain ⟨u₀, v₀, huv₀, hBuv₀⟩ := hoff_ex
  -- Step 2: any vertex with `B x x < 1` has a strictly positive off-diagonal outgoing edge
  have hout : ∀ x : Fin n, B x x < 1 → ∃ y : Fin n, y ≠ x ∧ 0 < B x y := by
    intro x hlt
    have hr := sum_row_of_mem_doublyStochastic hB x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hr
    have hsum_pos : 0 < ∑ y ∈ Finset.univ.erase x, B x y := by linarith
    by_contra hall
    push Not at hall
    have hle : ∑ y ∈ Finset.univ.erase x, B x y ≤ 0 :=
      Finset.sum_nonpos fun y hy ↦ hall y (Finset.mem_erase.mp hy).1
    linarith
  let nxt : Fin n → Fin n := fun x ↦ if h : B x x < 1 then (hout x h).choose else x
  have hlt_of_in : ∀ x y : Fin n, x ≠ y → 0 < B x y → B y y < 1 := by
    intro x y hxy hpos
    have hc := sum_col_of_mem_doublyStochastic hB y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hc
    have hge : B x y ≤ ∑ z ∈ Finset.univ.erase y, B z y :=
      Finset.single_le_sum (f := fun z ↦ B z y) (fun z _ ↦ nonneg_of_mem_doublyStochastic hB)
        (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩)
    linarith
  have hlt_of_out : ∀ x y : Fin n, x ≠ y → 0 < B x y → B x x < 1 := by
    intro x y hxy hpos
    have hr := sum_row_of_mem_doublyStochastic hB x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hr
    have hge : B x y ≤ ∑ z ∈ Finset.univ.erase x, B x z :=
      Finset.single_le_sum (f := fun z ↦ B x z) (fun z _ ↦ nonneg_of_mem_doublyStochastic hB)
        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
    linarith
  -- Step 3: iterate `nxt` starting from `u₀`
  let walk : ℕ → Fin n := fun m ↦ nxt^[m] u₀
  have hwalk_lt : ∀ m : ℕ, B (walk m) (walk m) < 1 := by
    intro m
    induction m with
    | zero => exact hlt_of_out u₀ v₀ huv₀ hBuv₀
    | succ m ih =>
      have hstep : walk (m + 1) = nxt (walk m) := Function.iterate_succ_apply' nxt m u₀
      rw [hstep]
      have hspec := (hout (walk m) ih).choose_spec
      have hnxt : nxt (walk m) = (hout (walk m) ih).choose := by simp only [nxt, ih, ↓reduceDIte]
      rw [hnxt]
      exact hlt_of_in (walk m) _ hspec.1.symm hspec.2
  have hwalk_step : ∀ m : ℕ, walk (m + 1) ≠ walk m ∧ 0 < B (walk m) (walk (m + 1)) := by
    intro m
    have hstep : walk (m + 1) = nxt (walk m) := Function.iterate_succ_apply' nxt m u₀
    have hlt := hwalk_lt m
    have hnxt : nxt (walk m) = (hout (walk m) hlt).choose := by simp only [nxt, hlt, ↓reduceDIte]
    rw [hstep, hnxt]
    exact (hout (walk m) hlt).choose_spec
  -- Step 4: shortest positive period by pigeonhole + `Nat.find`
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, walk i = walk (i + d) := by
    have hnotinj : ¬ Function.Injective (fun m : Fin (n + 1) ↦ walk m.1) := fun hinj ↦ by
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, heq, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.1 - a.1, by omega, a.1, by rw [show a.1 + (b.1 - a.1) = b.1 by omega]; exact heq⟩
    · exact ⟨a.1 - b.1, by omega, b.1, by rw [show b.1 + (a.1 - b.1) = a.1 by omega]; exact heq.symm⟩
  let k : ℕ := Nat.find hrep
  have hk_spec : 0 < k ∧ ∃ i : ℕ, walk i = walk (i + k) := Nat.find_spec hrep
  have hk_min : ∀ d : ℕ, d < k → ¬ (0 < d ∧ ∃ i : ℕ, walk i = walk (i + d)) :=
    fun d hd ↦ Nat.find_min hrep hd
  obtain ⟨i₀, hi₀⟩ := hk_spec.2
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    have hk1 : k = 1 := by omega
    rw [hk1] at hi₀
    exact (hwalk_step i₀).1 hi₀.symm
  let γ : Fin k → Fin n := fun m ↦ walk (i₀ + m.1)
  have hγ_inj : Function.Injective γ := by
    intro p q hpq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hk_min (q.1 - p.1) (by omega)
        ⟨by omega, i₀ + p.1, by rw [show i₀ + p.1 + (q.1 - p.1) = i₀ + q.1 by omega]; exact hpq⟩
    · exact hk_min (p.1 - q.1) (by omega)
        ⟨by omega, i₀ + q.1, by rw [show i₀ + q.1 + (p.1 - q.1) = i₀ + p.1 by omega]; exact hpq.symm⟩
  refine ⟨k, hk2, γ, hγ_inj, fun m ↦ ?_⟩
  dsimp only [γ]
  rw [finShift_val]
  by_cases hlt : m.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, ← Nat.add_assoc]
    exact (hwalk_step (i₀ + m.1)).2
  · have hm : m.1 + 1 = k := by omega
    have hstep_eq : i₀ + k = (i₀ + m.1) + 1 := by omega
    rw [hm, Nat.mod_self, add_zero, hi₀, hstep_eq]
    exact (hwalk_step (i₀ + m.1)).2

/-! ### Isolation of `I_n` and every permutation matrix, disconnectedness, and non-star-shapedness -/

/-- The identity matrix `I_n` is an isolated point of `starSet n` for every `n ≥ 3`. -/
private theorem exists_open_isolating_one {n : ℕ} (hn : 3 ≤ n) :
    ∃ U : Set (Matrix (Fin n) (Fin n) ℝ),
      IsOpen U ∧ (1 : Matrix (Fin n) (Fin n) ℝ) ∈ U ∧ U ∩ starSet n = {1} := by
  classical
  -- Index all valid `k`-cycles (`3 ≤ k ≤ n`) by a manifestly finite type
  let CycIdx := {p : (k : Fin (n + 1)) × (Fin k.1 → Fin n) // 3 ≤ p.1.1 ∧ Function.Injective p.2}
  let dirOf : CycIdx → Matrix (Fin n) (Fin n) ℝ := fun c ↦ cycleDir c.2.1 c.1.2 c.2.2
  let Udiag : Set (Matrix (Fin n) (Fin n) ℝ) := ⋂ i : Fin n, {B | 0 < B i i}
  let Ucurv : Set (Matrix (Fin n) (Fin n) ℝ) := ⋂ c : CycIdx, {B | permCoeff 2 B (dirOf c) < 0}
  let U : Set (Matrix (Fin n) (Fin n) ℝ) := Udiag ∩ Ucurv
  have hUdiag_open : IsOpen Udiag :=
    isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp (continuous_apply i))
  have hUcurv_open : IsOpen Ucurv :=
    isOpen_iInter_of_finite fun c ↦
      isOpen_lt (continuous_permCoeff 2 (dirOf c)) continuous_const
  have hU_open : IsOpen U := hUdiag_open.inter hUcurv_open
  have h1_mem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [Udiag, Set.mem_iInter, Set.mem_ofPred_eq, Matrix.one_apply_eq]
      intro _; norm_num
    · simp only [Ucurv, Set.mem_iInter, Set.mem_ofPred_eq]
      intro c
      exact permCoeff_two_one_cycleDir_neg c.2.1 c.1.2 c.2.2
  refine ⟨U, hU_open, h1_mem, ?_⟩
  ext B
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hB_diag, hB_curv⟩, hB_star⟩
    by_contra hne
    have hB_ds : B ∈ doublyStochastic ℝ (Fin n) := hB_star.1
    have hdiag_pos : ∀ i : Fin n, 0 < B i i := by
      simpa [Udiag] using hB_diag
    obtain ⟨k, hk2, γ, hγ_inj, hγ_pos⟩ := exists_pos_directed_cycle hB_ds hne
    have hk_le_n : k ≤ n := by
      have := Fintype.card_le_of_injective γ hγ_inj
      simpa using this
    -- Helper: if every negative entry of D lies where B > 0 and row/col sums of D vanish,
    -- then B + t D ∈ Ω_n for all sufficiently small t ≥ 0
    have hfeas_of_support : ∀ D : Matrix (Fin n) (Fin n) ℝ,
        (∀ i, ∑ j, D i j = 0) → (∀ j, ∑ i, D i j = 0) →
        (∀ i j, D i j < 0 → 0 < B i j) →
        ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → B + t • D ∈ doublyStochastic ℝ (Fin n) := by
      intro D hDr hDc hsupp
      let M : ℝ := 1 + ∑ p : Fin n × Fin n, |D p.1 p.2|
      have hM_pos : 0 < M := by
        have : 0 ≤ ∑ p : Fin n × Fin n, |D p.1 p.2| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      let negS : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ D p.1 p.2 < 0
      by_cases hneS : negS.Nonempty
      · obtain ⟨p₀, hp₀, hp₀min⟩ :=
          Finset.exists_min_image negS (fun p ↦ B p.1 p.2 / (-D p.1 p.2)) hneS
        have hDp₀ : D p₀.1 p₀.2 < 0 := (Finset.mem_filter.mp hp₀).2
        have hBp₀ : 0 < B p₀.1 p₀.2 := hsupp p₀.1 p₀.2 hDp₀
        set t₀ : ℝ := B p₀.1 p₀.2 / (-D p₀.1 p₀.2)
        have ht₀_pos : 0 < t₀ := div_pos hBp₀ (by linarith)
        refine ⟨t₀, ht₀_pos, fun t ht0 ht1 ↦ ?_⟩
        rw [mem_doublyStochastic_iff_sum]
        refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
        · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hDneg : D i j < 0
          · have hmem : (i, j) ∈ negS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDneg⟩
            have hle : t₀ ≤ B i j / (-D i j) := hp₀min (i, j) hmem
            have hle' : t ≤ B i j / (-D i j) := ht1.trans hle
            have hmul := (le_div_iff₀ (by linarith : 0 < -D i j)).mp hle'
            linarith
          · push Not at hDneg
            exact add_nonneg (nonneg_of_mem_doublyStochastic hB_ds) (mul_nonneg ht0 hDneg)
        · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hDr i, sum_row_of_mem_doublyStochastic hB_ds i]
          ring
        · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hDc j, sum_col_of_mem_doublyStochastic hB_ds j]
          ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hneS
        refine ⟨1, by norm_num, fun t ht0 _ ↦ ?_⟩
        rw [mem_doublyStochastic_iff_sum]
        refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
        · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          have hDnn : 0 ≤ D i j := by
            by_contra hlt; push Not at hlt
            have : (i, j) ∈ negS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            rw [hneS] at this; exact Finset.notMem_empty _ this
          exact add_nonneg (nonneg_of_mem_doublyStochastic hB_ds) (mul_nonneg ht0 hDnn)
        · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hDr i, sum_row_of_mem_doublyStochastic hB_ds i]
          ring
        · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hDc j, sum_col_of_mem_doublyStochastic hB_ds j]
          ring
    by_cases hk3 : 3 ≤ k
    · -- Case 1: cycle length k ≥ 3; use D = cycleDir hk3 γ hγ_inj
      let c : CycIdx := ⟨⟨⟨k, by omega⟩, γ⟩, hk3, hγ_inj⟩
      have hQ_all : ∀ c' : CycIdx, permCoeff 2 B (dirOf c') < 0 := by
        simpa [Ucurv] using hB_curv
      have hQ' : permCoeff 2 B (cycleDir hk3 γ hγ_inj) < 0 := hQ_all c
      have hsupp : ∀ i j, cycleDir hk3 γ hγ_inj i j < 0 → 0 < B i j := by
        intro i j hneg
        by_cases hij : i = j
        · subst hij; exact hdiag_pos i
        · -- Off-diagonal entry can be negative only along the directed cycle γ
          have hmem : ∃ m : Fin k, γ m = i := by
            by_contra hnot
            push Not at hnot
            rw [cycleDir_entry_zero_of_not_mem_left hk3 hγ_inj hnot j] at hneg
            linarith
          obtain ⟨m, rfl⟩ := hmem
          have hD_eq : cycleDir hk3 γ hγ_inj (γ m) j =
              (if Equiv.swap (γ ⟨0, by omega⟩) (γ ⟨1, by omega⟩) (γ m) = j then (1 : ℝ) else 0) -
              ((2 * (k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1))) *
                (if γ (finShift k (by omega) m) = j then (1 : ℝ) else 0) := by
            unfold cycleDir
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply,
              Matrix.one_apply, hij, ↓reduceIte, cyclePerm_apply_mem (by omega) hγ_inj m, sub_zero]
          rw [hD_eq] at hneg
          by_cases hsh : γ (finShift k (by omega) m) = j
          · rw [← hsh]; exact hγ_pos m
          · exfalso
            simp only [hsh, ↓reduceIte, mul_zero, sub_zero] at hneg
            split_ifs at hneg <;> linarith
      have hfeas := hfeas_of_support (cycleDir hk3 γ hγ_inj)
        (cycleDir_row_sum hk3 γ hγ_inj) (cycleDir_col_sum hk3 γ hγ_inj) hsupp
      exact not_isPermanentalStar_of_permCoeff_two_neg (by omega) hQ' hfeas hB_star
    · -- Case 2: cycle length k = 2; extend {γ 0, γ 1} by a third vertex w and use -cycleDir
      have hk2_eq : k = 2 := by omega
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      let v0 : Fin n := γ i0
      let v1 : Fin n := γ i1
      have hv01 : v0 ≠ v1 := hγ_inj.ne (by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega)
      have hB01 : 0 < B v0 v1 := by
        have h := hγ_pos i0
        have hsh : finShift k (by omega) i0 = i1 := by
          ext; rw [finShift_val]; dsimp only [i0, i1]; rw [Nat.mod_eq_of_lt (by omega)]
        simpa [v0, v1, hsh] using h
      have hB10 : 0 < B v1 v0 := by
        have h := hγ_pos i1
        have hsh : finShift k (by omega) i1 = i0 := by
          ext; rw [finShift_val]; dsimp only [i0, i1]; rw [show (1 : ℕ) + 1 = k by omega, Nat.mod_self]
        simpa [v0, v1, hsh] using h
      have hw_ex : ∃ w : Fin n, w ≠ v0 ∧ w ≠ v1 := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ {v0, v1} := by
          intro x _
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hx0 : x = v0
          · exact Or.inl hx0
          · exact Or.inr (hall x hx0)
        have hcard := Finset.card_le_card hsub
        have hle2 : n ≤ 2 := by
          calc n = (Finset.univ : Finset (Fin n)).card := by simp
            _ ≤ ({v0, v1} : Finset (Fin n)).card := hcard
            _ ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w, hw0, hw1⟩ := hw_ex
      let γ3 : Fin 3 → Fin n := ![v0, v1, w]
      have hγ3_inj : Function.Injective γ3 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only [γ3] at hab
        all_goals first | rfl | exact (hv01 hab).elim | exact (hv01 hab.symm).elim |
          exact (hw0 hab).elim | exact (hw0 hab.symm).elim |
          exact (hw1 hab).elim | exact (hw1 hab.symm).elim
      let c3 : CycIdx := ⟨⟨⟨3, by omega⟩, γ3⟩, le_rfl, hγ3_inj⟩
      have hQ3 : permCoeff 2 B (cycleDir le_rfl γ3 hγ3_inj) < 0 := by
        have := (by simpa [Ucurv] using hB_curv : ∀ c' : CycIdx, permCoeff 2 B (dirOf c') < 0) c3
        exact this
      have hQ3_neg : permCoeff 2 B (-cycleDir le_rfl γ3 hγ3_inj) < 0 := by
        rwa [permCoeff_two_neg_right]
      have hsupp_neg : ∀ i j, (-cycleDir le_rfl γ3 hγ3_inj) i j < 0 → 0 < B i j := by
        intro i j hneg
        by_cases hij : i = j
        · subst hij; exact hdiag_pos i
        · have hpos : 0 < cycleDir le_rfl γ3 hγ3_inj i j := by
            simpa using hneg
          have hmem : ∃ m : Fin 3, γ3 m = i := by
            by_contra hnot
            push Not at hnot
            rw [cycleDir_entry_zero_of_not_mem_left le_rfl hγ3_inj hnot j] at hpos
            linarith
          obtain ⟨m, rfl⟩ := hmem
          have hD_eq : cycleDir le_rfl γ3 hγ3_inj (γ3 m) j =
              (if Equiv.swap v0 v1 (γ3 m) = j then (1 : ℝ) else 0) -
              (5 / 6 : ℝ) * (if γ3 (finShift 3 (by omega) m) = j then (1 : ℝ) else 0) := by
            unfold cycleDir
            have ha56 : (2 * ((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1)) = 5 / 6 := by
              norm_num
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply,
              Matrix.one_apply, hij, ↓reduceIte, cyclePerm_apply_mem (by omega) hγ3_inj m, sub_zero, ha56]
            rfl
          rw [hD_eq] at hpos
          by_cases hsw : Equiv.swap v0 v1 (γ3 m) = j
          · fin_cases m
            · have hjv1 : j = v1 := by
                have : Equiv.swap v0 v1 v0 = j := by simpa [γ3] using hsw
                simpa using this.symm
              simpa [γ3, hjv1] using hB01
            · have hjv0 : j = v0 := by
                have : Equiv.swap v0 v1 v1 = j := by simpa [γ3] using hsw
                simpa using this.symm
              simpa [γ3, hjv0] using hB10
            · exfalso
              have hsw' : Equiv.swap v0 v1 w = j := by simpa [γ3] using hsw
              rw [Equiv.swap_apply_of_ne_of_ne hw0 hw1] at hsw'
              exact hij (by simpa [γ3] using hsw')
          · exfalso
            simp only [hsw, ↓reduceIte] at hpos
            split_ifs at hpos <;> linarith
      have hfeas_neg := hfeas_of_support (-cycleDir le_rfl γ3 hγ3_inj)
        (fun i ↦ by simp [Finset.sum_neg_distrib, cycleDir_row_sum])
        (fun j ↦ by simp [Finset.sum_neg_distrib, cycleDir_col_sum])
        hsupp_neg
      exact not_isPermanentalStar_of_permCoeff_two_neg (by omega) hQ3_neg hfeas_neg hB_star
  · rintro rfl
    exact ⟨h1_mem, isPermanentalStar_one⟩

/-- **Main Theorem (Topological Isolation, Disconnectedness, and Non-Star-Shapedness)**:
for every `n ≥ 3`, every permutation matrix is an isolated point of `starSet n`, so `starSet n`
is neither preconnected nor connected, and is not star-shaped about any of its points. -/
public theorem topological_isolation :
    ∀ n : ℕ, 3 ≤ n →
      (∀ σ : Equiv.Perm (Fin n),
        IsPermanentalStar (σ.permMatrix ℝ) ∧
        ∃ U : Set (Matrix (Fin n) (Fin n) ℝ),
          IsOpen U ∧ σ.permMatrix ℝ ∈ U ∧ U ∩ starSet n = {σ.permMatrix ℝ}) ∧
      ¬ IsPreconnected (starSet n) ∧
      ¬ IsConnected (starSet n) ∧
      ¬ ∃ B ∈ starSet n, StarConvex ℝ B (starSet n) := by
  intro n hn
  have hiso : ∀ σ : Equiv.Perm (Fin n),
      IsPermanentalStar (σ.permMatrix ℝ) ∧
      ∃ U : Set (Matrix (Fin n) (Fin n) ℝ),
        IsOpen U ∧ σ.permMatrix ℝ ∈ U ∧ U ∩ starSet n = {σ.permMatrix ℝ} := by
    intro σ
    refine ⟨isPermanentalStar_permMatrix σ, ?_⟩
    obtain ⟨U₀, hU₀_open, h1U₀, hU₀_eq⟩ := exists_open_isolating_one (n := n) hn
    let f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun B ↦ B.submatrix (⇑(σ⁻¹)) (⇑(1 : Equiv.Perm (Fin n)))
    have hf_cont : Continuous f := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact (continuous_apply j).comp (continuous_apply (σ⁻¹ i))
    let U : Set (Matrix (Fin n) (Fin n) ℝ) := f ⁻¹' U₀
    have hU_open : IsOpen U := hU₀_open.preimage hf_cont
    have hf_perm : f (σ.permMatrix ℝ) = 1 := by
      ext i j
      simp [f, Matrix.submatrix_apply, Matrix.one_apply]
    have hmem : σ.permMatrix ℝ ∈ U := by
      change f (σ.permMatrix ℝ) ∈ U₀
      rw [hf_perm]; exact h1U₀
    refine ⟨U, hU_open, hmem, ?_⟩
    ext B
    simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hBU, hBstar⟩
      have hfB_star : f B ∈ starSet n :=
        (isPermanentalStar_submatrix_iff σ⁻¹ (1 : Equiv.Perm (Fin n))).mpr hBstar
      have hfB_mem : f B ∈ U₀ ∩ starSet n := ⟨hBU, hfB_star⟩
      rw [hU₀_eq, Set.mem_singleton_iff] at hfB_mem
      ext i j
      have := congrFun (congrFun hfB_mem (σ i)) j
      simpa [f, Matrix.submatrix_apply, permMatrix_apply, Matrix.one_apply] using this
    · rintro rfl
      exact ⟨hmem, isPermanentalStar_permMatrix σ⟩
  -- Construct a second distinct permutation matrix `P₂ = swap 0 1`
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega
  let τ : Equiv.Perm (Fin n) := Equiv.swap v0 v1
  have hPne : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ τ.permMatrix ℝ := by
    intro h
    have := congrFun (congrFun h v0) v0
    simp [τ, hv01.symm] at this
  obtain ⟨h1_star, U₁, hU₁_open, h1U₁, hU₁_eq⟩ := hiso 1
  have h1_eq : ((1 : Equiv.Perm (Fin n)).permMatrix ℝ) = 1 := Matrix.permMatrix_one
  rw [h1_eq] at h1_star h1U₁ hU₁_eq
  -- Non-preconnectedness via the clopen singleton `{1}` in `starSet n`
  have hnot_pre : ¬ IsPreconnected (starSet n) := by
    intro hpre
    let V : Set (Matrix (Fin n) (Fin n) ℝ) := {(1 : Matrix (Fin n) (Fin n) ℝ)}ᶜ
    have hV_open : IsOpen V := isOpen_compl_singleton
    have hsub : starSet n ⊆ U₁ ∪ V := by
      intro B _
      by_cases hB : B = 1
      · exact Or.inl (hB ▸ h1U₁)
      · exact Or.inr hB
    have hneU : (starSet n ∩ U₁).Nonempty := ⟨1, h1_star, h1U₁⟩
    have hneV : (starSet n ∩ V).Nonempty := ⟨τ.permMatrix ℝ, (hiso τ).1, hPne.symm⟩
    obtain ⟨X, hX_star, hXU, hXV⟩ := hpre U₁ V hU₁_open hV_open hsub hneU hneV
    have hX1 : X = 1 := by
      have hmem : X ∈ U₁ ∩ starSet n := ⟨hXU, hX_star⟩
      rw [hU₁_eq, Set.mem_singleton_iff] at hmem
      exact hmem
    exact hXV hX1
  have hnot_conn : ¬ IsConnected (starSet n) := fun h ↦ hnot_pre h.isPreconnected
  -- Non-star-shapedness: pick a permutation matrix `P ≠ B` and approach `P` along the segment `[B, P]`
  have hnot_star : ¬ ∃ B ∈ starSet n, StarConvex ℝ B (starSet n) := by
    rintro ⟨B, _, hsc⟩
    have hexP : ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ ≠ B := by
      by_cases hB1 : B = 1
      · exact ⟨τ, hB1 ▸ hPne.symm⟩
      · exact ⟨1, by simpa [Matrix.permMatrix_one] using Ne.symm hB1⟩
    obtain ⟨σ, hσne⟩ := hexP
    obtain ⟨hPstar, U, hU_open, hPU, hU_eq⟩ := hiso σ
    let P := σ.permMatrix ℝ
    let seg : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (1 - t) • B + t • P
    have hseg_cont : Continuous seg :=
      (continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)
    have hseg1 : seg 1 = P := by simp [seg]
    have hpre_open : IsOpen (seg ⁻¹' U) := hU_open.preimage hseg_cont
    have h1_in : (1 : ℝ) ∈ seg ⁻¹' U := by simpa [hseg1] using hPU
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open 1 h1_in
    set t : ℝ := max (1 / 2) (1 - ε / 2)
    have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
    have ht_nn : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
    have ht_dist : dist t 1 < ε := by
      rw [Real.dist_eq, abs_lt]
      have hge : 1 - ε / 2 ≤ t := le_max_right _ _
      constructor <;> linarith
    have hsegt_U : seg t ∈ U := hball ht_dist
    have hsegt_star : seg t ∈ starSet n := hsc hPstar (by linarith) ht_nn (by ring)
    have hsegt_eq : seg t = P := by
      have hmem : seg t ∈ U ∩ starSet n := ⟨hsegt_U, hsegt_star⟩
      rw [hU_eq, Set.mem_singleton_iff] at hmem
      exact hmem
    have hdiff : (1 - t) • (B - P) = 0 := by
      have : seg t - P = (1 - t) • (B - P) := by
        dsimp only [seg]; ext i j; simp; ring
      rw [← this, hsegt_eq, sub_self]
    have hBP : B - P = 0 := (smul_eq_zero.mp hdiff).resolve_left (by linarith)
    exact hσne (sub_eq_zero.mp hBP).symm
  exact ⟨hiso, hnot_pre, hnot_conn, hnot_star⟩

end PermanentalStars
