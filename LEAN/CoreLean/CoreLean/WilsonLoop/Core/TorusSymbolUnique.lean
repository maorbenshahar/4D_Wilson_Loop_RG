import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
import CoreLean.WilsonLoop.Core.TorusSymbol
import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Subgroup.ZMultiplesPi
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Weak

/-!
# A symbol of a family on the tori is unique off its singular points

Supplement `S-sec:symbols`, "Symbols": a quantity given on each torus by a family `g_K(q', q)`
is read as one function `𝓜(p', p)` of the momenta ("whose symbols do not depend on `K`"), to which
`S-lem:infinite-volume` applies. That reading needs the symbol to be determined by the family:
the pairs of momenta `(p_{q'}, p_q)` of the labels, `q ≠ 0` and `q' ∉ ℤq`, of the tori of large
side are dense modulo `2π`, so the periodicity and the continuity determine a symbol off its
singular points from the values of the family (`IsTorusSymbolOf.eqOn`). With at least two
directions the condition `q' ∉ ℤq` removes no neighbourhood: of `q'`, `q' + e_i`, `q' + e_j`
(`i ≠ j`) one is not a multiple of `q` (`Pi.exists_add_notMem_zmultiples`), and momenta
`2πw_K/K` at bounded distance in the labels tend to their limit (`tendsto_toLp_two_pi_mul_div`).

Consequently the hypotheses of `S-lem:infinite-volume` on a symbol are properties of the family:
two symbols of one family are infinite-volume integrands together
(`IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff`), and a symbol computed by the rules of the
symbols can stand for any other.

## Main statements

* `IsTorusSymbolOf.eqOn`: two symbols of one family agree off the union of their singular sets;
  `IsTorusSymbolOf.eqOn_symbolZero`: for symbols independent of the external momentum, off
  `p' ≡ 0`.
* `IsTorusSymbolOf.dense_regularSet`, `IsTorusSymbolAlong.eq_of_continuous`: the regular set is
  dense, so two symbols of one family which are continuous everywhere are equal;
  `IsTorusSymbolAlong.eq_of_weaklyContDiff`: the same for weakly continuous symbols.
* `IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff`: two symbols of one family are infinite-volume
  integrands together.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

open Filter Function Topology
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι]

/-! ### Uniqueness of the symbols -/

namespace IsTorusSymbolOf

variable {E : Type*} [TopologicalSpace E] {S S' : Finset ℤ}
  {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E}
  {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- A symbol takes the same value at momenta that agree modulo `2π ℤ^ι`. -/
theorem apply_eq_of_sub_mem (h : IsTorusSymbolOf S g M) {p' p r' r : EuclideanSpace ℝ ι}
    (hp' : p' - r' ∈ EuclideanSpace.cubicLattice ι π)
    (hp : p - r ∈ EuclideanSpace.cubicLattice ι π) : M p' p = M r' r := by
  calc M p' p = M (r' + (p' - r')) (r + (p - r)) := by rw [add_sub_cancel, add_sub_cancel]
    _ = M r' r := by rw [h.periodic_left _ hp', h.periodic_right _ hp]

/-- The regular set `{(p', p) | p ≢ 0, p' ≢ -kp for k ∈ S}` of the symbols is open. -/
theorem isOpen_regularSet (S : Finset ℤ) : IsOpen {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
    0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2)} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_lt continuous_const (continuous_momentumDist.comp continuous_snd)).inter
    (isOpen_biInter_finset fun k _ ↦ isOpen_lt continuous_const
      (continuous_momentumDist.comp (continuous_fst.add (continuous_snd.const_smul k))))

/-- **A symbol of a family is unique off its singular points** (Supplement `S-sec:symbols`,
"Symbols": the symbol "does not depend on `K`" and is read off the family): two symbols `M`, `M'`
of one family on the tori, with singular points `p' ≡ -kp` for `k ∈ S` and `k ∈ S'`, agree where
`p ≢ 0` and `p' ≢ -kp` for `k ∈ S ∪ S'`, if there are at least two directions.

The momenta `x_K = 2π v_K / K` and `x'_K = 2π w_K / K`, with `v_K` the nearest integer vector to
`K p / 2π` and `w_K` that to `K p' / 2π` shifted by `0`, `e_i` or `e_j` so that its label is not a
multiple of that of `v_K` (`Pi.exists_add_notMem_zmultiples`), tend to `p` and `p'`
(`tendsto_toLp_two_pi_mul_div`); modulo `2π` they are the momenta of labels of the torus of side
`K`, at which both symbols are the family (`IsTorusSymbolAlong.eventually_apply_torusMomentum`), and
both symbols are continuous at `(p', p)`. -/
theorem eqOn [Nontrivial ι] [T2Space E] (h : IsTorusSymbolOf S g M) (h' : IsTorusSymbolOf S' g M') :
    Set.EqOn (uncurry M) (uncurry M')
      {x | 0 < momentumDist x.2 ∧ ∀ k ∈ S ∪ S', 0 < momentumDist (x.1 + k • x.2)} := by
  rintro ⟨p', p⟩ ⟨hp, hk⟩
  -- the labels of the momenta near `p` and `p'`
  set v : ℕ+ → ι → ℤ := fun K i ↦ round (K * p i / (2 * π))
  have hδ (K : ℕ+) : ∃ δ : ι → ℤ, (∀ i, |δ i| ≤ 1) ∧ (1 < (K : ℕ) →
      (fun i ↦ ((round (K * p' i / (2 * π)) + δ i : ℤ) : ZMod K)) ∉
        AddSubgroup.zmultiples fun i ↦ (v K i : ZMod K)) := by
    by_cases hK : 1 < (K : ℕ)
    · have : Fact (1 < (K : ℕ)) := ⟨hK⟩
      obtain ⟨δ, hδ, hq⟩ := Pi.exists_add_notMem_zmultiples (fun i ↦ (v K i : ZMod K))
        fun i ↦ (round (K * p' i / (2 * π)) : ZMod K)
      exact ⟨δ, hδ, fun _ ↦ by simpa only [Int.cast_add, Pi.add_def] using hq⟩
    · exact ⟨0, by simp, fun h ↦ absurd h hK⟩
  choose δ hδ hq using hδ
  set w : ℕ+ → ι → ℤ := fun K i ↦ round (K * p' i / (2 * π)) + δ K i
  set x : ℕ+ → EuclideanSpace ℝ ι := fun K ↦ WithLp.toLp 2 fun i ↦ 2 * π * v K i / K
  set x' : ℕ+ → EuclideanSpace ℝ ι := fun K ↦ WithLp.toLp 2 fun i ↦ 2 * π * w K i / K
  have hx : Tendsto x atTop (𝓝 p) :=
    tendsto_toLp_two_pi_mul_div (C := 1 / 2) fun K i ↦ by
      rw [abs_sub_comm]; exact abs_sub_round _
  have hx' : Tendsto x' atTop (𝓝 p') :=
    tendsto_toLp_two_pi_mul_div (C := 1 / 2 + 1) fun K i ↦ by
      have h₁ := abs_sub_round (K * p' i / (2 * π))
      have h₂ : |(δ K i : ℝ)| ≤ 1 := by exact_mod_cast hδ K i
      rw [abs_sub_comm] at h₁
      calc |((round (K * p' i / (2 * π)) + δ K i : ℤ) : ℝ) - K * p' i / (2 * π)|
          = |((round (K * p' i / (2 * π)) : ℝ) - K * p' i / (2 * π)) + δ K i| := by
            push_cast; ring_nf
        _ ≤ 1 / 2 + 1 := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hxx := hx'.prodMk_nhds hx
  have hcont {T : Finset ℤ} {N : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
      (hN : IsTorusSymbolOf T g N) (hT : T ⊆ S ∪ S') :
      Tendsto (fun K ↦ uncurry N (x' K, x K)) atTop (𝓝 (uncurry N (p', p))) :=
    ((hN.continuousOn.continuousAt ((isOpen_regularSet T).mem_nhds
      ⟨hp, fun k hk' ↦ hk k (hT hk')⟩)).tendsto).comp hxx
  -- at the momenta of the labels both symbols are the family
  have hpos : ∀ᶠ K in atTop, 0 < momentumDist (x K) :=
    ((continuous_momentumDist.tendsto p).comp hx).eventually (lt_mem_nhds hp)
  have heq : ∀ᶠ K in atTop, uncurry M (x' K, x K) = uncurry M' (x' K, x K) := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum, hpos,
      (tendsto_PNat_val_atTop_atTop.eventually (eventually_gt_atTop 1))] with K hM hM' hK hK1
    set q : ι → ZMod K := fun i ↦ (v K i : ZMod K)
    set q' : ι → ZMod K := fun i ↦ (w K i : ZMod K)
    have hlat : x K - torusMomentum q ∈ EuclideanSpace.cubicLattice ι π :=
      toLp_sub_torusMomentum_mem_cubicLattice fun _ ↦ rfl
    have hlat' : x' K - torusMomentum q' ∈ EuclideanSpace.cubicLattice ι π :=
      toLp_sub_torusMomentum_mem_cubicLattice fun _ ↦ rfl
    have hq0 : q ≠ 0 := by
      rw [← momentumDist_torusMomentum_pos_iff, ← momentumDist_add_of_mem hlat,
        sub_add_cancel]
      exact hK
    have hq'q : q' ∉ AddSubgroup.zmultiples q := hq K hK1
    simp only [uncurry_apply_pair]
    rw [h.apply_eq_of_sub_mem hlat' hlat, h'.apply_eq_of_sub_mem hlat' hlat, hM q hq0 q' hq'q,
      hM' q hq0 q' hq'q]
  exact tendsto_nhds_unique ((hcont h Finset.subset_union_left).congr' heq)
    (hcont h' Finset.subset_union_right)

/-- **A symbol at `0` is unique off `p' ≡ 0`**: two symbols of one family that do not depend on
the external momentum, with the singular points `p' ≡ 0` (`S = {0}`, the propagators and the
symbols at `b = 0` of the vertex families), agree where `p' ≢ 0` (`IsTorusSymbolOf.eqOn`, at any
`p ≢ 0`). -/
theorem eqOn_symbolZero [Nontrivial ι] [T2Space E] {f f' : EuclideanSpace ℝ ι → E}
    (h : IsTorusSymbolOf {0} g fun p' _ ↦ f p') (h' : IsTorusSymbolOf {0} g fun p' _ ↦ f' p') :
    Set.EqOn f f' {p' | 0 < momentumDist p'} := by
  intro p' hp'
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  -- the external momentum `p = (π, …, π)` is `≢ 0`
  have hp : 0 < momentumDist (WithLp.toLp 2 fun _ : ι ↦ π) :=
    momentumDist_toLp_pos_iff.2 fun h ↦ Real.Angle.pi_ne_zero (congrFun h i)
  exact h.eqOn h' (x := (p', WithLp.toLp 2 fun _ ↦ π))
    ⟨hp, by simpa using hp'⟩

/-- **The regular set of the symbols is dense**: for almost every `p` (`p ≢ 0`) and then almost
every `p'` (`p' ≢ -kp` for `k ∈ S`) the pair `(p', p)` is regular (`ae_momentumDist_add_pos`,
`ae_momentumDist_add_zsmul_pos`), and a set of full measure is dense. -/
theorem dense_regularSet [Nonempty ι] (S : Finset ℤ) : Dense {x : EuclideanSpace ℝ ι ×
    EuclideanSpace ℝ ι | 0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2)} := by
  refine MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume) ?_
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.ae_prod_iff_ae_ae
    (isOpen_regularSet S).measurableSet, MeasureTheory.Measure.ae_ae_comm
    (p := fun p' p ↦ 0 < momentumDist p ∧ ∀ k ∈ S, 0 < momentumDist (p' + k • p))
    (isOpen_regularSet S).measurableSet]
  filter_upwards [ae_momentumDist_add_pos (0 : EuclideanSpace ℝ ι)] with p hp
  filter_upwards [ae_momentumDist_add_zsmul_pos S p] with p' hp'
  exact ⟨by simpa using hp, hp'⟩

end IsTorusSymbolOf

namespace IsTorusSymbolAlong

variable {E : Type*} [TopologicalSpace E] {S S' : Finset ℤ}
  {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E}
  {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **A symbol of a family which is continuous everywhere is unique**: two symbols of one family,
continuous at every pair of momenta, agree off their singular points (`IsTorusSymbolOf.eqOn`), a
dense set (`IsTorusSymbolOf.dense_regularSet`), hence everywhere.  This is the case of the
trigonometric polynomials, the symbols of the local operators and of their vertices. -/
theorem eq_of_continuous [Nontrivial ι] [T2Space E] (h : IsTorusSymbolOf S g M)
    (h' : IsTorusSymbolOf S' g M') (hM : Continuous (uncurry M)) (hM' : Continuous (uncurry M')) :
    M = M' :=
  funext fun p' ↦ funext fun p ↦ congrFun (Continuous.ext_on
    (IsTorusSymbolOf.dense_regularSet (ι := ι) (S ∪ S')) hM hM' (h.eqOn h')) (p', p)

/-- **A symbol of a family which is weakly continuous everywhere is unique**, with values in a
complex vector space with its module topology: the linear forms of two such symbols are continuous
symbols of the linear forms of the family (`IsTorusSymbolAlong.map`), hence equal
(`IsTorusSymbolAlong.eq_of_continuous`), and the linear forms separate the points.  This is the
form in which the symbols of the vertices, operators on a cell, are smooth
(`VertexSymbols.IsContDiff`). -/
theorem eq_of_weaklyContDiff [Nontrivial ι] {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsModuleTopology ℂ F] {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → F}
    {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F} (h : IsTorusSymbolOf S g M)
    (h' : IsTorusSymbolOf S' g M') (hM : WeaklyContDiff ℂ 0 (uncurry M))
    (hM' : WeaklyContDiff ℂ 0 (uncurry M')) : M = M' := by
  funext p' p
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ ?_
  have hφ : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  have hφM := (h.map hφ).eq_of_continuous (h'.map hφ) (hM φ).continuous (hM' φ).continuous
  rw [map_sub, congrFun (congrFun hφM p') p, sub_self]

end IsTorusSymbolAlong

/-! ### The hypotheses of `S-lem:infinite-volume` are properties of the family -/

variable {E : Type*} [NormedAddCommGroup E] {K : Finset ℤ} {s : ℝ}
  {M N : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **Two symbols of one family are infinite-volume integrands together** (Supplement
`S-sec:symbols`, "Symbols", and `S-lem:infinite-volume`): with singular sets in `K` and at least
two directions, they agree off the singular points of `K` (`IsTorusSymbolOf.eqOn`), which is all
that `IsInfiniteVolumeIntegrand K s` sees (`IsInfiniteVolumeIntegrand.congr`). So the bounds of
`S-lem:infinite-volume` may be proved on any symbol of the family, such as the one computed by the
rules of the symbols. -/
theorem IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff [Nontrivial ι] {S S' : Finset ℤ}
    {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E} (h : IsTorusSymbolOf S g M)
    (h' : IsTorusSymbolOf S' g N) (hS : S ⊆ K) (hS' : S' ⊆ K) :
    IsInfiniteVolumeIntegrand K s M ↔ IsInfiniteVolumeIntegrand K s N := by
  have hMN : Set.EqOn (uncurry M) (uncurry N)
      {x | 0 < momentumDist x.2 ∧ ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2)} :=
    fun x hx ↦ h.eqOn h' ⟨hx.1, fun k hk ↦ hx.2 k (Finset.union_subset hS hS' hk)⟩
  exact ⟨fun hM ↦ hM.congr hMN, fun hN ↦ hN.congr hMN.symm⟩

end CoreLean.WilsonLoop
