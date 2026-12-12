import CoreLean.WilsonLoop.Core.ParameterCoefficientProd

/-!
# The coefficient of a multilinear map of factors in separate parameters

If the parameters of `σ` are split into pairwise disjoint sets `σ k`, `k ∈ K`, and a function is
a multilinear map `J` of factors `f k` each of which reads, among the parameters of `σ`, only those
of `σ k`, then its coefficient of `σ` in the expansion in parameters (Core,
`lem:parameter-expansion`) is `J` of the coefficients of the factors:
`(J ∘ (f k)_k)_σ = J(((f k)_{σ k})_k)`.  This is the step of `[WL]` `lem:word-expansion` in which
"the operations `∫_0^1 ds(Δ) ∂_{s(Δ)}` of the cubes of a component act only on the factors of its
group, and the word is multilinear in its factors"; it generalises the Core's
`lem:fluctuation-identity`(iii) (`ParamExp.coeff_union_bilin`), the bilinear case.

## Main statements

* `ParamExp.boxDiff_biUnion_multilinear`: the algebraic identity for the alternating sums over the
  corners of the boxes, for any multilinear map over a commutative ring.
* `ParamExp.analyticOnNhd_unitBox_biUnion_of_dependsOn`: a factor blind to the other parameters is
  analytic on the box of `σ` if it is analytic on the box of its own parameters;
  `ParamExp.analyticOnNhd_unitBox_biUnion_multilinear`: so is a continuous multilinear map of such
  factors.
* `ParamExp.coeff_biUnion_multilinear`: `(J ∘ (f k)_k)_σ = J(((f k)_{σ k})_k)` for factors blind to
  the parameters of the other sets.
* `ParamExp.coeff_eq_multilinear_of_eqOn`: the form local to the box: if `f(p) = J((f k)(p_k))_k`
  at the points `p` of the box, `p_k` the point which is `p` on `σ k` and the base point elsewhere,
  then `f_σ = J(((f k)_{σ k})_k)`.

## Implementation notes

The coefficient is the alternating sum over the corners of the box (`ParamExp.coeff_eq_boxDiff`);
the corners of the box of `σ = ⋃_k σ k` are the families of corners of the boxes of the `σ k`, and
the sign of a corner is the product of the signs of its parts, so the identity is the expansion of
`J` of sums (`MultilinearMap.map_sum_finset`).

## References

* `[WL]` (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), the proof of
  `lem:word-expansion`.
* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`,
  `lem:fluctuation-identity`(iii).
-/

open Function Finset

noncomputable section

namespace CoreLean.ParamExp

/-! ### The alternating sums -/

section BoxDiff

variable {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {K : Type*} [Fintype K]
  {𝕜 : Type*} [CommRing 𝕜] {G : K → Type*} [∀ k, AddCommGroup (G k)] [∀ k, Module 𝕜 (G k)]
  {H : Type*} [AddCommGroup H] [Module 𝕜 H] {σ : K → Finset ι}

/-- For pairwise disjoint sets `σ k` and `r k ⊆ σ k`, `(⋃_l r l) ∩ σ k = r k`. -/
private theorem biUnion_inter_eq (hσ : Pairwise (Disjoint on σ)) {r : K → Finset ι}
    (hr : ∀ k, r k ⊆ σ k) (k : K) : univ.biUnion r ∩ σ k = r k := by
  ext i
  rw [Finset.mem_inter, mem_biUnion]
  refine ⟨fun ⟨⟨l, _, hl⟩, hk⟩ ↦ ?_, fun h ↦ ⟨⟨k, mem_univ k, h⟩, hr k h⟩⟩
  obtain rfl : l = k := by
    by_contra hlk
    exact disjoint_left.1 (hσ hlk) (hr l hl) hk
  exact hl

/-- **The alternating sum of a multilinear map of factors in separate parameters** is the map of
the alternating sums of the factors: for pairwise disjoint `σ k` and factors `f k` blind to the
parameters of `⋃_l σ l` outside `σ k`,
`boxDiff (⋃_k σ k) (J ∘ (f k)_k) s = J((boxDiff (σ k) (f k) s)_k)`. -/
theorem boxDiff_biUnion_multilinear (J : (Π k, G k) →ₘₗ[𝕜] H)
    (hσ : Pairwise (Disjoint on σ)) {f : ∀ k, (ι → R) → G k}
    (hf : ∀ k, DependsOn (f k) (↑(univ.biUnion σ \ σ k))ᶜ) (s : ι → R) :
    boxDiff (univ.biUnion σ) (fun p ↦ J fun k ↦ f k p) s =
      J fun k ↦ boxDiff (σ k) (f k) s := by
  classical
  set S := univ.biUnion σ
  simp_rw [boxDiff_eq_sum_smul 𝕜, J.map_sum_finset, J.map_smul_univ]
  symm
  refine sum_nbij' (fun r ↦ univ.biUnion r) (fun τ k ↦ τ ∩ σ k) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hr
    exact Finset.mem_powerset.2 (biUnion_subset_biUnion_of_subset_left _ (subset_univ _) |>.trans
      (biUnion_mono fun k _ ↦ hr k))
  · intro τ _
    simp
  · intro r hr
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hr
    exact funext (biUnion_inter_eq hσ hr)
  · intro τ hτ
    rw [Finset.mem_powerset] at hτ
    rw [← inter_biUnion, inter_eq_left.2 hτ]
  · intro r hr
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hr
    -- the sign of the corner is the product of the signs of its parts
    have hsd : S \ univ.biUnion r = univ.biUnion fun k ↦ σ k \ r k := by
      ext i
      simp only [S, mem_sdiff, mem_biUnion, mem_univ, true_and, not_exists]
      refine ⟨fun ⟨⟨k, hk⟩, h⟩ ↦ ⟨k, hk, h k⟩, fun ⟨k, hk, hr'⟩ ↦ ⟨⟨k, hk⟩, fun l hl ↦ ?_⟩⟩
      rcases eq_or_ne l k with rfl | hlk
      · exact hr' hl
      · exact disjoint_left.1 (hσ hlk) (hr l hl) hk
    have hcard : (S \ univ.biUnion r).card = ∑ k, (σ k \ r k).card := by
      rw [hsd, card_biUnion fun k _ l _ hkl ↦
        (hσ hkl).mono sdiff_subset sdiff_subset]
    rw [hcard, ← Finset.prod_pow_eq_pow_sum]
    simp only [RingHom.id_apply]
    congr 1
    refine congrArg J (funext fun k ↦ hf k fun i hi ↦ ?_)
    -- the corners agree on the parameters of `σ k` and outside `⋃_l σ l`
    simp only [Set.mem_compl_iff, mem_coe, mem_sdiff, not_and, not_not] at hi
    by_cases hik : i ∈ σ k
    · have : i ∈ univ.biUnion r ↔ i ∈ r k := by
        rw [← biUnion_inter_eq hσ hr k, Finset.mem_inter, and_iff_left hik]
      by_cases hir : i ∈ r k
      · simp [piecewise_eq_of_mem _ _ _ (this.2 hir), hir]
      · simp [piecewise_eq_of_notMem _ _ _ (mt this.1 hir), hir, hik, S,
          mem_biUnion.2 ⟨k, mem_univ k, hik⟩]
    · have hiS : i ∉ S := fun h ↦ hik (hi h)
      have hir : i ∉ univ.biUnion r := fun h ↦ hiS
        (biUnion_mono (fun k _ ↦ hr k) h)
      simp [piecewise_eq_of_notMem _ _ _ hir, piecewise_eq_of_notMem _ _ _ hiS,
        piecewise_eq_of_notMem _ _ _ hik, piecewise_eq_of_notMem _ _ _ (fun h ↦ hik (hr k h))]

end BoxDiff

/-! ### The coefficients -/

section Coeff

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {K : Type*} [Fintype K] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {F : K → Type*} [∀ k, NormedAddCommGroup (F k)]
  [∀ k, NormedSpace ℂ (F k)] {σ : K → Finset ι}

/-- **A factor blind to the other parameters is analytic on the box of all of them**: if `f` is
analytic on the box of `σ k` and does not read the parameters of `⋃_l σ l` outside `σ k`, it is
analytic on the box of `⋃_l σ l`. -/
theorem analyticOnNhd_unitBox_biUnion_of_dependsOn {k : K} {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hd : DependsOn f (↑(univ.biUnion σ \ σ k))ᶜ) (hf : AnalyticOnNhd ℂ f (unitBox (σ k) s)) :
    AnalyticOnNhd ℂ f (unitBox (univ.biUnion σ) s) := by
  have h := analyticOnNhd_unitBox_union_of_dependsOn disjoint_sdiff_self_right hd hf
  rwa [union_sdiff_of_subset (subset_biUnion_of_mem σ (mem_univ k))] at h

/-- **A continuous multilinear map of factors blind to the parameters of the other sets is analytic
on the box of all of them.** -/
theorem analyticOnNhd_unitBox_biUnion_multilinear (J : ContinuousMultilinearMap ℂ F E)
    {f : ∀ k, (ι → ℂ) → F k} {s : ι → ℂ} (hd : ∀ k, DependsOn (f k) (↑(univ.biUnion σ \ σ k))ᶜ)
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) (unitBox (σ k) s)) :
    AnalyticOnNhd ℂ (fun p ↦ J fun k ↦ f k p) (unitBox (univ.biUnion σ) s) := fun p hp ↦
  ContinuousMultilinearMap.analyticAt_apply.comp₂ analyticAt_const
    (AnalyticAt.pi fun k ↦ analyticOnNhd_unitBox_biUnion_of_dependsOn (hd k) (hf k) p hp)

variable [CompleteSpace E] [∀ k, CompleteSpace (F k)]

/-- **The coefficient of a multilinear map of factors in separate parameters** (the proof of
`[WL]` `lem:word-expansion`; Core, `lem:fluctuation-identity`(iii)): for pairwise disjoint sets
`σ k` of parameters, factors `f k` analytic on the boxes of the `σ k` and blind to the parameters
of the other sets, and a continuous multilinear `J`,
`(J ∘ (f k)_k)_{⋃_k σ k} = J(((f k)_{σ k})_k)` at every base point. -/
theorem coeff_biUnion_multilinear (J : ContinuousMultilinearMap ℂ F E)
    (hσ : Pairwise (Disjoint on σ)) {f : ∀ k, (ι → ℂ) → F k} {s : ι → ℂ}
    (hd : ∀ k, DependsOn (f k) (↑(univ.biUnion σ \ σ k))ᶜ)
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) (unitBox (σ k) s)) :
    coeff (univ.biUnion σ) (fun p ↦ J fun k ↦ f k p) s = J fun k ↦ coeff (σ k) (f k) s := by
  rw [coeff_eq_boxDiff (analyticOnNhd_unitBox_biUnion_multilinear J hd hf),
    funext fun k ↦ coeff_eq_boxDiff (hf k)]
  exact boxDiff_biUnion_multilinear J.toMultilinearMap hσ hd s

/-- **The coefficient of a multilinear map of factors, in the form local to the box** (the proof
of `[WL]` `lem:word-expansion`: "the operations `∫_0^1 ds(Δ) ∂_{s(Δ)}` of the cubes of a component
act only on the factors of its group, and the word is multilinear in its factors"): for pairwise
disjoint sets `σ k` of parameters, if at every point `p` of the box of `⋃_k σ k` at `s`,
`f(p) = J((f k)(p_k))_k)` with `p_k = (σ k).piecewise p s`, the point which is `p` on `σ k` and `s`
elsewhere, then `f_{⋃_k σ k} = J(((f k)_{σ k})_k)`.  No independence of the factors is asked:
they are read at the restricted points only. -/
theorem coeff_eq_multilinear_of_eqOn (J : ContinuousMultilinearMap ℂ F E)
    (hσ : Pairwise (Disjoint on σ)) {f : (ι → ℂ) → E} {g : ∀ k, (ι → ℂ) → F k} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox (univ.biUnion σ) s))
    (hg : ∀ k, AnalyticOnNhd ℂ (g k) (unitBox (σ k) s))
    (h : ∀ p ∈ unitBox (univ.biUnion σ) s, f p = J fun k ↦ g k ((σ k).piecewise p s)) :
    coeff (univ.biUnion σ) f s = J fun k ↦ coeff (σ k) (g k) s := by
  have hg' k := analyticOnNhd_comp_piecewise (hg k)
  have hd k : DependsOn (fun p ↦ g k ((σ k).piecewise p s)) (↑(univ.biUnion σ \ σ k))ᶜ :=
    (dependsOn_comp_piecewise (g k) s).mono fun i hi ↦ by simp [hi]
  rw [coeff_congr_of_eqOn hf (analyticOnNhd_unitBox_biUnion_multilinear J hd hg') h,
    coeff_biUnion_multilinear J hσ hd hg']
  exact congrArg J (funext fun k ↦ coeff_comp_piecewise (hg k))

end Coeff

end CoreLean.ParamExp
