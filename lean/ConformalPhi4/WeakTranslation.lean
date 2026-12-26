/- Translation invariance in weak form. See `eq_of_weak_translation`. -/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Convolution

set_option linter.unusedSectionVars false

namespace ConformalPhi4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

instance volume_isNegInvariant : (volume : Measure E).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq⟩

-- Product of functions of separate coordinates.
def prodFun (f : ι → E → ℝ) (x : ι → E) : ℝ := ∏ i, f i (x i)

-- Smooth product test with separated compact supports.
structure IsProdTest (U : Set (ι → E)) (f : ι → E → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  compact : ∀ i, HasCompactSupport (f i)
  support : (Set.univ.pi fun i => tsupport (f i)) ⊆ U

lemma prodFun_eq_zero {f : ι → E → ℝ} {x : ι → E}
    (hx : x ∉ Set.univ.pi fun i => tsupport (f i)) : prodFun f x = 0 := by
  simp only [Set.mem_univ_pi, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

lemma contDiff_prodFun {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (prodFun f) :=
  contDiff_prod fun i _ => (hf i).comp (contDiff_apply ℝ E i)

lemma tsupport_prodFun_subset (f : ι → E → ℝ) :
    tsupport (prodFun f) ⊆ Set.univ.pi fun i => tsupport (f i) := by
  refine closure_minimal ?_ (isClosed_set_pi fun i _ => isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (prodFun_eq_zero h)

lemma hasCompactSupport_prodFun {f : ι → E → ℝ} (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (prodFun f) :=
  (isCompact_univ_pi fun i => hf i).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_prodFun_subset f)

-- Normalized smooth bump of the chosen radius.
noncomputable def bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E) :=
  ⟨r / 2, r, by positivity, by linarith⟩

-- Mollifier centered at a specified point.
noncomputable def moll (r : ℝ) (hr : 0 < r) : E → ℝ := (bump (E := E) r hr).normed volume

lemma moll_smooth (r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (moll (E := E) r hr) :=
  (bump r hr).contDiff_normed

lemma moll_support (r : ℝ) (hr : 0 < r) :
    tsupport (moll (E := E) r hr) = closedBall 0 r :=
  (bump r hr).tsupport_normed_eq

lemma moll_nonneg (r : ℝ) (hr : 0 < r) (x : E) : 0 ≤ moll r hr x :=
  (bump r hr).nonneg_normed x

lemma moll_integral (r : ℝ) (hr : 0 < r) : ∫ x : E, moll r hr x = 1 :=
  (bump r hr).integral_normed

lemma moll_neg (r : ℝ) (hr : 0 < r) (x : E) : moll r hr (-x) = moll r hr x :=
  (bump r hr).normed_neg x

-- Product of the one-point mollifiers.
noncomputable def pmoll (r : ℝ) (hr : 0 < r) : (ι → E) → ℝ := prodFun fun _ => moll r hr

lemma tendsto_pmoll_conv {T' : (ι → E) → F} (hm : AEStronglyMeasurable T' volume) {z : ι → E}
    (hc : ContinuousAt T' z) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (pmoll (δ / (n + 1)) (by positivity)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T') z) atTop (𝓝 (T' z)) := by
  refine convolution_tendsto_right (φ := fun n : ℕ => pmoll (δ / (n + 1)) (by positivity))
    (g := fun _ => T') (k := fun _ => z) ?_ ?_ ?_ ?_ ?_ tendsto_const_nhds
  · exact Eventually.of_forall fun n x => Finset.prod_nonneg fun i _ => moll_nonneg _ _ _
  · refine Eventually.of_forall fun n => ?_
    show ∫ x : ι → E, ∏ i, moll (δ / (n + 1)) _ (x i) = 1
    rw [integral_fintype_prod_volume_eq_prod (fun (_ : ι) x => moll (δ / ((n : ℝ) + 1)) _ x)]
    simp [moll_integral]
  · rw [tendsto_smallSets_iff]
    intro t ht
    obtain ⟨η, hη, hηt⟩ := Metric.mem_nhds_iff.1 ht
    have : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat δ |>.comp (tendsto_add_atTop_nat 1) |>.congr
        (by intro n; simp)
    filter_upwards [this.eventually_lt_const hη] with n hn
    intro x hx
    apply hηt
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff hη).2 fun i => ?_
    have hxi : x i ∈ tsupport (moll (E := E) (δ / ((n : ℝ) + 1)) (by positivity)) := by
      have := tsupport_prodFun_subset _ (subset_tsupport _ hx)
      exact this i (mem_univ i)
    rw [moll_support, mem_closedBall_zero_iff] at hxi
    exact hxi.trans_lt hn
  · exact Eventually.of_forall fun _ => hm
  · exact hc.tendsto.comp tendsto_snd

lemma isProdTest_moll {U : Set (ι → E)} {z : ι → E} {r : ℝ} (hr : 0 < r)
    (hU : closedBall z r ⊆ U) : IsProdTest U fun i t => moll r hr (z i - t) := by
  refine ⟨fun i => (moll_smooth r hr).comp (contDiff_const.sub contDiff_id), fun i => ?_, ?_⟩
  · exact ((bump r hr).hasCompactSupport_normed).comp_homeomorph (Homeomorph.subLeft (z i))
  · intro t ht
    refine hU (mem_closedBall.2 ((dist_pi_le_iff hr.le).2 fun i => ?_))
    have : tsupport (fun u => moll (E := E) r hr (z i - u)) ⊆ closedBall (z i) r := by
      refine closure_minimal ?_ isClosed_closedBall
      intro u hu
      have : z i - u ∈ tsupport (moll (E := E) r hr) := subset_tsupport _ hu
      rw [moll_support, mem_closedBall_zero_iff] at this
      rwa [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact this (ht i (mem_univ i))

lemma exists_approx {U : Set (ι → E)} (hU : IsOpen U) {x : ι → E} (hx : x ∈ U) :
    ∃ f : ℕ → ι → E → ℝ, (∀ n, IsProdTest U (f n)) ∧ ∀ T : (ι → E) → F, ContinuousOn T U →
      Tendsto (fun n => ∫ y, prodFun (f n) y • T y) atTop (𝓝 (T x)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hle : ∀ n : ℕ, δ / ((n : ℝ) + 1) ≤ δ := fun n =>
    div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  refine ⟨fun n i t => moll (δ / ((n : ℝ) + 1)) (by positivity) (x i - t),
    fun n => isProdTest_moll (by positivity) ((closedBall_subset_closedBall (hle n)).trans hball),
    fun T hT => ?_⟩
  set K := closedBall x δ with hK
  have hKc : IsCompact K := isCompact_closedBall x δ
  have hKx : K ∈ 𝓝 x := closedBall_mem_nhds x hδ
  have hint : Integrable (K.indicator T) volume :=
    (integrable_indicator_iff hKc.measurableSet).2 ((hT.mono hball).integrableOn_compact hKc)
  have hcont : ContinuousAt (K.indicator T) x :=
    ((hT.mono hball).continuousAt hKx).congr
      (eventually_of_mem hKx fun t ht => (indicator_of_mem ht T).symm)
  have h := tendsto_pmoll_conv hint.aestronglyMeasurable hcont hδ
  rw [indicator_of_mem (mem_closedBall_self hδ.le)] at h
  refine h.congr fun n => ?_
  rw [convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show pmoll _ _ (x - t) • K.indicator T t = _
  by_cases ht : t ∈ K
  · rw [indicator_of_mem ht]; rfl
  · have h1 : prodFun (fun i t => moll (δ / ((n : ℝ) + 1)) (by positivity) (x i - t)) t = 0 := by
      refine prodFun_eq_zero fun hmem => ht ?_
      exact (isProdTest_moll (U := K) _ (closedBall_subset_closedBall (hle n))).support hmem
    have h2 : pmoll (δ / ((n : ℝ) + 1)) (by positivity) (x - t) = 0 := h1
    simp only [h1, h2, zero_smul]

lemma exists_hasFDerivAt_conv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] [μ.IsNegInvariant] {f : G → ℝ} (hfc : HasCompactSupport f)
    (hfs : ContDiff ℝ 1 f) {T' : G → F} (hT' : LocallyIntegrable T' μ) (z v : G) :
    ∃ D : G →L[ℝ] F, HasFDerivAt (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] T') D z ∧
      D v = ∫ t, (fderiv ℝ f (z - t) v) • T' t ∂μ := by
  refine ⟨_, hfc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hfs hT' z, ?_⟩
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply]
  · rfl
  · exact ((hfc.fderiv ℝ).convolutionExists_left _
      (hfs.continuous_fderiv one_ne_zero) hT' z).integrable_swap

theorem eq_of_weak_translation {T : (ι → E) → F} {U : Set (ι → E)} (hU : IsOpen U)
    (hT : ContinuousOn T U) (v : ι → E)
    (hw : ∀ h : ι → E → ℝ, IsProdTest U h → ∫ y, (fderiv ℝ (prodFun h) y v) • T y = 0)
    (y : ι → E) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, y + s • v ∈ U) : T (y + v) = T y := by
  classical

  set seg : Set (ι → E) := (fun s : ℝ => y + s • v) '' Icc 0 1 with hsegdef
  have hsegc : IsCompact seg := isCompact_Icc.image (by fun_prop)
  have hsegU : seg ⊆ U := by rintro _ ⟨s, hs, rfl⟩; exact hseg s hs
  obtain ⟨δ, hδ, hδU⟩ := hsegc.exists_cthickening_subset_open hU hsegU
  set K := cthickening δ seg with hK
  have hKc : IsCompact K := hsegc.cthickening
  have hKU : K ⊆ U := hδU
  set T' : (ι → E) → F := K.indicator T with hT'
  have hTK : IntegrableOn T K volume := (hT.mono hKU).integrableOn_compact hKc
  have hT'int : Integrable T' volume := (integrable_indicator_iff hKc.measurableSet).2 hTK

  let ρ : (r : ℝ) → 0 < r → (ι → E) → ℝ := fun r hr => pmoll r hr
  have hρs : ∀ r hr, ContDiff ℝ ∞ (ρ r hr) := fun r hr => contDiff_prodFun fun _ => moll_smooth r hr
  have hρc : ∀ r hr, HasCompactSupport (ρ r hr) := fun r hr =>
    hasCompactSupport_prodFun fun _ => (bump r hr).hasCompactSupport_normed
  let Φ : (r : ℝ) → 0 < r → (ι → E) → F := fun r hr =>
    (ρ r hr) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T'

  have hder : ∀ r (hr : 0 < r), r ≤ δ → Φ r hr (y + v) = Φ r hr y := by
    intro r hr hrδ
    have hD : ∀ z, ∃ D : (ι → E) →L[ℝ] F, HasFDerivAt (Φ r hr) D z ∧
        D v = ∫ t, (fderiv ℝ (ρ r hr) (z - t) v) • T' t := fun z =>
      exists_hasFDerivAt_conv volume (hρc r hr) ((hρs r hr).of_le (by simp))
        hT'int.locallyIntegrable z v
    have hzero : ∀ s ∈ Icc (0 : ℝ) 1,
        ∫ t, (fderiv ℝ (ρ r hr) (y + s • v - t) v) • T' t = 0 := by
      intro s hs
      set z := y + s • v with hz
      have hzseg : z ∈ seg := ⟨s, hs, rfl⟩

      let h : ι → E → ℝ := fun i t => moll r hr (z i - t)
      have hsupp : (Set.univ.pi fun i => tsupport (h i)) ⊆ K := by
        intro t ht
        refine mem_cthickening_of_dist_le t z δ seg hzseg ?_
        refine (dist_pi_le_iff hδ.le).2 fun i => ?_
        have : tsupport (h i) ⊆ closedBall (z i) r := by
          refine closure_minimal ?_ isClosed_closedBall
          intro u hu
          have : z i - u ∈ tsupport (moll (E := E) r hr) := subset_tsupport _ hu
          rw [moll_support, mem_closedBall_zero_iff] at this
          rwa [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact (this (ht i (mem_univ i))).trans hrδ
      have hh : IsProdTest U h := by
        refine ⟨fun i => (moll_smooth r hr).comp (contDiff_const.sub contDiff_id), fun i => ?_,
          hsupp.trans hKU⟩
        exact ((bump r hr).hasCompactSupport_normed).comp_homeomorph (Homeomorph.subLeft (z i))
      have hfd : ∀ t, fderiv ℝ (prodFun h) t v = - fderiv ℝ (ρ r hr) (z - t) v := by
        intro t
        have h1 : prodFun h = fun t => ρ r hr (z - t) := rfl
        have h2 : HasFDerivAt (fun t : ι → E => z - t) (-(ContinuousLinearMap.id ℝ (ι → E))) t :=
          (hasFDerivAt_id (𝕜 := ℝ) t).const_sub z
        have h3 : HasFDerivAt (ρ r hr) (fderiv ℝ (ρ r hr) (z - t)) (z - t) :=
          ((hρs r hr).differentiable (by simp) _).hasFDerivAt
        rw [h1]
        refine (congrArg (fun D : (ι → E) →L[ℝ] ℝ => D v) (h3.comp t h2).fderiv).trans ?_
        simp
      have := hw h hh
      rw [← neg_eq_zero, ← integral_neg, ← this]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hfd t, neg_smul]
      by_cases ht : t ∈ K
      · simp [hT', indicator_of_mem ht]
      · have h6 : fderiv ℝ (prodFun h) t = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem =>
            ht (hsupp (tsupport_prodFun_subset h (tsupport_fderiv_subset ℝ hmem)))
        have h5 : fderiv ℝ (ρ r hr) (z - t) v = 0 := by
          have h7 := hfd t
          rw [h6] at h7
          simpa using h7.symm
        simp [h5]
    have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => Φ r hr (y + s • v)) 0 (Icc 0 1) s := by
      intro s hs
      have h1 : HasDerivAt (fun s : ℝ => y + s • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add y
      obtain ⟨D, hD1, hD2⟩ := hD (y + s • v)
      have h2 := hD1.comp_hasDerivAt s h1
      rw [hD2, hzero s hs] at h2
      exact h2.hasDerivWithinAt
    have := constant_of_derivWithin_zero (fun s hs => (hg s hs).differentiableWithinAt)
      (fun s hs => (hg s (Ico_subset_Icc_self hs)).derivWithin
        (uniqueDiffOn_Icc one_pos s (Ico_subset_Icc_self hs))) 1 (right_mem_Icc.2 zero_le_one)
    simpa using this

  have hlim : ∀ z ∈ seg, Tendsto (fun n : ℕ => Φ (δ / (n + 1)) (by positivity) z) atTop (𝓝 (T z)) := by
    intro z hz
    have hcont : ContinuousAt T' z := by
      have hnhds : K ∈ 𝓝 z := by
        refine mem_of_superset (ball_mem_nhds z hδ) fun t ht => ?_
        exact mem_cthickening_of_dist_le t z δ seg hz (le_of_lt ht)
      have h1 : ContinuousAt T z := (hT.mono hKU).continuousAt hnhds
      exact h1.congr (eventually_of_mem hnhds fun t ht => (indicator_of_mem ht T).symm)
    have hval : T' z = T z := indicator_of_mem (self_subset_cthickening seg hz) T
    rw [← hval]
    exact tendsto_pmoll_conv hT'int.aestronglyMeasurable hcont hδ
  have h0 : y ∈ seg := ⟨0, by simp, by simp⟩
  have h1 : y + v ∈ seg := ⟨1, by simp, by simp⟩
  refine tendsto_nhds_unique (hlim _ h1) ((hlim _ h0).congr fun n => ?_)
  refine (hder _ _ ?_).symm
  exact div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

end ConformalPhi4
