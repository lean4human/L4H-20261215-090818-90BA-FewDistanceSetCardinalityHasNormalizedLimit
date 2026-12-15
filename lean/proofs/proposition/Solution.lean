import Target
import Mathlib

-- Use indicator vectors of fixed-size subsets for the lower bound.

open scoped BigOperators

abbrev FewPoint (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def fewDistances {d : ℕ} (A : Finset (FewPoint d)) : Finset ℝ :=
  A.offDiag.image fun p => dist p.1 p.2

theorem mem_fewDistances {d : ℕ} {A : Finset (FewPoint d)} {r : ℝ} :
    r ∈ fewDistances A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r := by
  unfold fewDistances
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, hp, hr⟩
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,hne,hr⟩
  · rintro ⟨x,hx,y,hy,hne,hr⟩
    exact ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩,hr⟩

theorem fewDistances_pos {d : ℕ} {A : Finset (FewPoint d)} {r : ℝ}
    (hr : r ∈ fewDistances A) : 0 < r := by
  obtain ⟨x,_,y,_,hne,rfl⟩ := mem_fewDistances.mp hr
  exact dist_pos.mpr hne

noncomputable def indicatorPoint {d : ℕ} (u : Finset (Fin d)) : FewPoint d :=
  WithLp.toLp 2 fun i => if i ∈ u then 1 else 0

theorem indicatorPoint_injective (d : ℕ) : Function.Injective (@indicatorPoint d) := by
  intro u v h
  ext i
  have hi := congrArg (fun x : FewPoint d => x i) h
  change (if i ∈ u then (1 : ℝ) else 0) = (if i ∈ v then 1 else 0) at hi
  by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;> simp_all

theorem dist_sq_indicator {d : ℕ} (u v : Finset (Fin d)) :
    dist (indicatorPoint u) (indicatorPoint v) ^ 2 =
      (u.card : ℝ) + (v.card : ℝ) - 2 * ((u ∩ v).card : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  have he (i : Fin d) :
      dist (indicatorPoint u i) (indicatorPoint v i) ^ 2 =
        (if i ∈ u then (1 : ℝ) else 0) + (if i ∈ v then 1 else 0) -
        2 * (if i ∈ u ∩ v then 1 else 0) := by
    change dist (if i ∈ u then (1 : ℝ) else 0) (if i ∈ v then 1 else 0) ^ 2 = _
    by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;>
      norm_num [hu,hv,Finset.mem_inter,Real.dist_eq]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

noncomputable def fixedWeightPoints (d s : ℕ) : Finset (FewPoint d) :=
  ((Finset.univ : Finset (Fin d)).powersetCard s).map ⟨indicatorPoint, indicatorPoint_injective d⟩

theorem fixedWeightPoints_card (d s : ℕ) : (fixedWeightPoints d s).card = d.choose s := by
  simp [fixedWeightPoints, Finset.card_powersetCard]

theorem fixedWeightPoints_distances (d s : ℕ) :
    (fewDistances (fixedWeightPoints d s)).card ≤ s := by
  classical
  let candidates := (Finset.range s).image (fun t => Real.sqrt (2 * (s - t : ℕ)))
  have hsub : fewDistances (fixedWeightPoints d s) ⊆ candidates := by
    intro r hr
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_fewDistances.mp hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    change indicatorPoint u ≠ indicatorPoint v at hne
    have hU := (Finset.mem_powersetCard.mp hu).2
    have hV := (Finset.mem_powersetCard.mp hv).2
    have hI : (u ∩ v).card ≤ s :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hU
    have he := dist_sq_indicator u v
    rw [hU,hV] at he
    have hdist : 0 < dist (indicatorPoint u) (indicatorPoint v) := dist_pos.mpr hne
    have hT : (u ∩ v).card < s := by
      by_contra! hm
      have hh : (u ∩ v).card = s := le_antisymm hI hm
      rw [hh] at he
      nlinarith
    change dist (indicatorPoint u) (indicatorPoint v) ∈ candidates
    rw [← Real.sqrt_sq hdist.le]
    have hcast : ((s - (u ∩ v).card : ℕ) : ℝ) = (s : ℝ) - ((u ∩ v).card : ℝ) :=
      Nat.cast_sub hI
    have hsquare : dist (indicatorPoint u) (indicatorPoint v) ^ 2 =
        2 * (s - (u ∩ v).card : ℕ) := by rw [hcast]; linarith
    rw [hsquare]
    exact Finset.mem_image.mpr ⟨(u ∩ v).card,Finset.mem_range.mpr hT,rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range s))

-- Embed the points into the evaluations of homogeneous polynomials.

open scoped BigOperators
open MvPolynomial

abbrev FewVar (d : ℕ) := Option (Option (Fin d))

noncomputable def fewEvaluation {d : ℕ} (q : FewPoint d) : FewVar d → ℝ
  | none => 1
  | some none => ∑ i : Fin d, q i ^ 2
  | some (some i) => q i

noncomputable def fewFactor {d : ℕ} (p : FewPoint d) (r : ℝ) : MvPolynomial (FewVar d) ℝ :=
  X (some none) - ∑ i : Fin d, C (2 * p i) * X (some (some i)) +
    C ((∑ i : Fin d, p i ^ 2) - r ^ 2) * X none

theorem fewFactor_hom {d : ℕ} (p : FewPoint d) (r : ℝ) :
    (fewFactor p r).IsHomogeneous 1 := by
  unfold fewFactor
  refine ((isHomogeneous_X ℝ _).sub (IsHomogeneous.sum _ _ _ ?_)).add
    (isHomogeneous_C_mul_X _ _)
  intro i _
  exact isHomogeneous_C_mul_X _ _

theorem fewFactor_eval {d : ℕ} (p q : FewPoint d) (r : ℝ) :
    eval (fewEvaluation q) (fewFactor p r) = dist p q ^ 2 - r ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [fewFactor, map_add, map_sub, eval_sum, map_mul, eval_X, eval_C,
    fewEvaluation, Real.dist_eq, sq_abs]
  have he : (∑ i : Fin d, (p i - q i)^2) =
      (∑ i : Fin d, p i^2) + (∑ i : Fin d, q i^2) -
        (∑ i : Fin d, 2 * p i * q i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

noncomputable def fewPolynomial {d s : ℕ} (A : Finset (FewPoint d)) (p : FewPoint d) :
    MvPolynomial (FewVar d) ℝ :=
  X none ^ (s - (fewDistances A).card) * ∏ r ∈ fewDistances A, fewFactor p r

theorem fewPolynomial_hom {d s : ℕ} (A : Finset (FewPoint d))
    (hA : (fewDistances A).card ≤ s) (p : FewPoint d) :
    (fewPolynomial (s := s) A p).IsHomogeneous s := by
  have hprod : (∏ r ∈ fewDistances A, fewFactor p r).IsHomogeneous (fewDistances A).card := by
    simpa using IsHomogeneous.prod (fewDistances A) (fewFactor p) (fun _ => 1)
      (fun r _ => fewFactor_hom p r)
  have h := (isHomogeneous_X_pow (R := ℝ) (none : FewVar d) (s - (fewDistances A).card)).mul hprod
  simpa [fewPolynomial, Nat.sub_add_cancel hA] using h

theorem fewPolynomial_eval {d s : ℕ} (A : Finset (FewPoint d)) (p q : FewPoint d) :
    eval (fewEvaluation q) (fewPolynomial (s := s) A p) =
      ∏ r ∈ fewDistances A, (dist p q ^ 2 - r ^ 2) := by
  simp [fewPolynomial, fewEvaluation, fewFactor_eval]

private theorem fewPolynomial_eval_ne {d s : ℕ} (A : Finset (FewPoint d))
    (p q : A) (hne : p ≠ q) :
    eval (fewEvaluation q.val) (fewPolynomial (s := s) A p.val) = 0 := by
  rw [fewPolynomial_eval]
  have hm : dist p.val q.val ∈ fewDistances A :=
    mem_fewDistances.mpr ⟨p.val,p.property,q.val,q.property,Subtype.val_injective.ne hne,rfl⟩
  exact Finset.prod_eq_zero hm (sub_self _)

private theorem fewPolynomial_eval_self {d s : ℕ} (A : Finset (FewPoint d)) (p : A) :
    eval (fewEvaluation p.val) (fewPolynomial (s := s) A p.val) ≠ 0 := by
  rw [fewPolynomial_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  have hp := fewDistances_pos hr
  simp [ne_of_gt hp]

theorem fewPolynomial_linearIndependent {d s : ℕ} (A : Finset (FewPoint d))
    (hA : (fewDistances A).card ≤ s) :
    LinearIndependent ℝ (fun p : A =>
      (⟨fewPolynomial (s := s) A p.val, fewPolynomial_hom A hA p.val⟩ :
        homogeneousSubmodule (FewVar d) ℝ s)) := by
  let H := homogeneousSubmodule (FewVar d) ℝ s
  let f : A → H := fun p => ⟨fewPolynomial (s := s) A p.val, fewPolynomial_hom A hA p.val⟩
  let evaluate (p : A) : H →ₗ[ℝ] ℝ :=
    (MvPolynomial.aeval (fewEvaluation p.val)).toLinearMap.comp H.subtype
  let dual (p : A) : H →ₗ[ℝ] ℝ := (evaluate p (f p))⁻¹ • evaluate p
  change LinearIndependent ℝ f
  apply LinearIndependent.of_pairwise_dual_eq_zero_one f dual
  · intro i j hne
    change (evaluate i (f i))⁻¹ * eval (fewEvaluation i.val) (fewPolynomial (s := s) A j.val) = 0
    rw [fewPolynomial_eval_ne A j i hne.symm, mul_zero]
  · intro i
    change (evaluate i (f i))⁻¹ * evaluate i (f i) = 1
    exact inv_mul_cancel₀ (fewPolynomial_eval_self A i)

private theorem homogeneous_card {σ : Type} [Fintype σ] (s : ℕ) :
    Module.finrank ℝ (homogeneousSubmodule σ ℝ s) = (Fintype.card σ + s - 1).choose s ∧
      Module.Finite ℝ (homogeneousSubmodule σ ℝ s) := by
  classical
  let exponents := {m : σ →₀ ℕ | m.degree = s}
  let enumeration := (Finset.univ : Finset σ).finsuppAntidiag s
  have he : ∀ m : σ →₀ ℕ, m ∈ exponents ↔ m ∈ enumeration := by
    intro m
    simp [exponents, enumeration, Finsupp.degree_eq_sum]
  let e : exponents ≃ enumeration := Equiv.subtypeEquivRight he
  let : Fintype exponents := Fintype.ofEquiv enumeration e.symm
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let iso := AddMonoidAlgebra.supportedEquivFinsupp (R := ℝ) (S := ℝ) exponents
  constructor
  · rw [iso.finrank_eq, Module.finrank_finsupp_self, Fintype.card_congr e, Fintype.card_coe,
      Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]
  · exact Module.Finite.of_surjective iso.symm.toLinearMap iso.symm.surjective

theorem fewDistances_upper {d s : ℕ} (A : Finset (FewPoint d))
    (hA : (fewDistances A).card ≤ s) : A.card ≤ (d + 1 + s).choose s := by
  have ⟨hcard, hfinite⟩ := homogeneous_card (σ := FewVar d) s
  let := hfinite
  have h := (fewPolynomial_linearIndependent A hA).fintype_card_le_finrank
  rw [Fintype.card_coe, hcard] at h
  simp only [FewVar,Fintype.card_option,Fintype.card_fin] at h
  simpa [show d + 1 + 1 + s - 1 = d + 1 + s by omega] using h

-- Compare the two binomial bounds after normalization.

open Filter
open scoped Topology

theorem shiftedChoose_limit (s k : ℕ) :
    Tendsto (fun d : ℕ => (((d + k).choose s : ℕ) : ℝ) / (d : ℝ) ^ s)
      atTop (𝓝 (1 / (s.factorial : ℝ))) := by
  have hbase : Tendsto (fun d : ℕ => (d : ℝ) * (d : ℝ)⁻¹) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp [hd']
  have hs : Tendsto (fun d : ℕ => (d.choose s : ℝ) * ((d : ℝ)⁻¹) ^ s)
      atTop (𝓝 (1 / (s.factorial : ℝ))) := by
    simpa using ProbabilityTheory.tendsto_choose_mul_pow_atTop s hbase
  have hratio : Tendsto (fun d : ℕ => ((d + k : ℕ) : ℝ) * (d : ℝ)⁻¹)
      atTop (𝓝 1) := by
    have hzero : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using
        (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun d : ℕ => (1 : ℝ) / d) atTop (𝓝 0))
    have hk : Tendsto (fun d : ℕ => (k : ℝ) * (d : ℝ)⁻¹) atTop (𝓝 ((k : ℝ) * 0)) :=
      tendsto_const_nhds.mul hzero
    convert hbase.add hk using 1
    · ext d
      push_cast
      ring
    · simp
  have hmul := (hs.comp (tendsto_add_atTop_nat k)).mul (hratio.pow s)
  rw [one_pow, mul_one] at hmul
  apply hmul.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hdk : ((d + k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : d + k ≠ 0)
  change ((d + k).choose s : ℝ) * (((d + k : ℕ) : ℝ)⁻¹) ^ s *
      (((d + k : ℕ) : ℝ) * (d : ℝ)⁻¹) ^ s = _
  rw [mul_pow, div_eq_mul_inv]
  calc
    _ = ((d + k).choose s : ℝ) * ((((d + k : ℕ) : ℝ)⁻¹ * ((d + k : ℕ) : ℝ)) ^ s) *
        ((d : ℝ)⁻¹) ^ s := by rw [mul_pow]; ring
    _ = _ := by rw [inv_mul_cancel₀ hdk, one_pow, mul_one, inv_pow]

def attainableFewSizes (s d : ℕ) : Set ℕ :=
  {m | ∃ A : Finset (FewPoint d), A.card = m ∧ (fewDistances A).card ≤ s}

theorem attainableFewSizes_eq (s d : ℕ) :
    attainableFewSizes s d = {m | ∃ A : Finset (FewPoint d), A.card = m ∧
      ({r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r} : Set ℝ).ncard ≤ s} := by
  have h (A : Finset (FewPoint d)) : ({r : ℝ | ∃ x ∈ A, ∃ y ∈ A,
      x ≠ y ∧ dist x y = r} : Set ℝ) = ↑(fewDistances A) := by
    ext r
    exact mem_fewDistances.symm
  ext m
  simp [attainableFewSizes, h]

theorem attainableFewSizes_greatest (s d : ℕ) : ∃ m, IsGreatest (attainableFewSizes s d) m := by
  have hbounded : BddAbove (attainableFewSizes s d) := by
    refine ⟨(d + 1 + s).choose s, ?_⟩
    rintro m ⟨A,rfl,hA⟩
    exact fewDistances_upper A hA
  apply hbounded.exists_isGreatest_of_nonempty
  exact ⟨d.choose s, fixedWeightPoints d s, fixedWeightPoints_card d s,
    fixedWeightPoints_distances d s⟩

theorem attainableFewSizes_bounds (s d m : ℕ) (h : IsGreatest (attainableFewSizes s d) m) :
    d.choose s ≤ m ∧ m ≤ (d + 1 + s).choose s := by
  refine ⟨h.2 ⟨fixedWeightPoints d s, fixedWeightPoints_card d s,
    fixedWeightPoints_distances d s⟩, ?_⟩
  obtain ⟨A,rfl,hA⟩ := h.1
  exact fewDistances_upper A hA

theorem wishpool_solution : wishpool_target_prop := by
  intro s _
  choose g hg using attainableFewSizes_greatest s
  refine ⟨g, ?_, 1 / (s.factorial : ℝ), ?_⟩
  · intro d _
    change IsGreatest {m | ∃ A : Finset (FewPoint d), A.card = m ∧
      ({r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r} : Set ℝ).ncard ≤ s} (g d)
    rw [← attainableFewSizes_eq s d]
    exact hg d
  have hlo := shiftedChoose_limit s 0
  have hhi := shiftedChoose_limit s (1 + s)
  have hLo : Tendsto (fun d : ℕ => (d.choose s : ℝ) / (d : ℝ) ^ s)
      atTop (𝓝 (1 / (s.factorial : ℝ))) := by simpa using hlo
  have hHi : Tendsto (fun d : ℕ => ((d + 1 + s).choose s : ℝ) / (d : ℝ) ^ s)
      atTop (𝓝 (1 / (s.factorial : ℝ))) := by simpa [Nat.add_assoc] using hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hHi ?_ ?_
  · intro d
    have hb := (attainableFewSizes_bounds s d (g d) (hg d)).1
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)
  · intro d
    have hb := (attainableFewSizes_bounds s d (g d) (hg d)).2
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)
