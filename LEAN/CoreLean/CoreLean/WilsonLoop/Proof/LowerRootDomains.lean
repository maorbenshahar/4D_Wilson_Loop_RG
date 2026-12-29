module

public import CoreLean.WilsonLoop.Proof.ConstantThresholds
public import CoreLean.WilsonLoop.Proof.LowerBoxGaugesRuns
public import CoreLean.WilsonLoop.Proof.LowerRootRuns

/-!
# The domains of the lower readings at the minimiser roots, and the radii of the tube

Core `prop:lower-scale-chain`, "The cell terms", with `lem:sets-in-spaces`: on the regular part
`Q_*(□) ∩ Λ_j` of a cell a pair of the constructions lies in the space of `def:pair-space`, if its
real part agrees there with the base of a minimiser root of `def:evaluation-pairs`(i), or with a
transform of the base.  The base is regular in proportion to its plaquettes for the sequence of the
root cut at the index `j` (`MinimiserRoot.IsAdmissible.mem_regularFields_truncate`), so that the
gauges of the boxes and the derived charts exist.

The second part removes the conditions on the numbers from the theorem at the backgrounds: the
radius `ᾱ₀` of the regular terms is small beyond a threshold of the block size, and the radii of
the constructions are small for small `γ`.

## Main statements

* `MinimiserRoot.IsAdmissible.exists_regularField_order`: the regular field of a root on a subset of
  the domain `Ω_j` of the label, for a trivial and for a nontrivial base.
* `exists_hasLowerRegularGauges_minimiserRoot`: the inputs of `lem:sets-in-spaces` at a root.
* `exists_mem_lowerRegular_minimiserRoot`: the regular part of a cell at a root;
  `exists_eventually_mem_lowerRegular_minimiserRoot_tubeRadii`: the same at the roots of the runs.
* `exists_eventually_mem_lowerRegular_background_tubeRadii`: the regular part of a cell at the
  backgrounds, with the radii `ᾱ₀`, `ᾱ₁` of the terms and those of the tube.

## References

Core `prop:lower-scale-chain`, `lem:sets-in-spaces`, `def:evaluation-pairs`(i), `def:pair-space`,
`lem:gauge-margin`; [WL] `app:conditions`, stage 3.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Filter LatticePaths Blocks Finset RetainedSmallField

open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Root

variable {C : CubeSystem} {A : ConstructionNumbers C G} {R : ℕ} [NeZero R] {d : MinimiserRoot A R}
  {n m j : ℕ} {ℓ : Label C n} {X Y : Finset (Site C.size)}

/-- **The regular field of a minimiser root on a subset of a domain of the label** (Core
`prop:lower-scale-chain`, `lem:sets-in-spaces`, `def:evaluation-pairs`(i)): on a part `X ⊆ Ω_j` of
the set `Y` of the root, `j ≤ m`, the base agrees with a field which is regular with the constant
`2L²B₃ a` for a sequence of domains with a block size of at least `M`, whose domain of the index `j`
contains `X`, on a set which contains the margin of `X` of the width `M a_{j-1}`.  For `j = 0` the
set `X` has to lie in the support of the label, on which the root is read. -/
theorem MinimiserRoot.IsAdmissible.exists_regularField_order (h : d.IsAdmissible ℓ m Y)
    (hK : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG) (hjm : j ≤ m) (hjn : j ≤ n)
    (hXY : X ⊆ Y) (hX : X ⊆ ℓ.Ω j) (hX₀ : j = 0 → X ⊆ ℓ.support) {a : ℝ} (ha : 0 ≤ a)
    (hαa : d.α j ≤ a) (hc : (C.L : ℝ) ^ 2 * a ≤ regAvgSmallConst G A.boundary.r C.L)
    (hs : 2 * ((C.L : ℝ) ^ 2 * a) ≤ A.K.εStar A.Kd A.boundary.eMc) :
    ∃ (e : ℕ) (he : e ≤ C.mT) (T : ℕ) (D : DomainSeq C.toScales e he T)
      (W : Finset (Site C.size)) (V : GField G C.size), C.eM ≤ e ∧ 1 ≤ T ∧ X ⊆ D.Ω j ∧
      siteNbhd X (C.M * C.L ^ (j - 1)) ⊆ W ∧
      SupportField.restrict W V ∈ regularFields D W A.boundary.hG (2 * (C.L : ℝ) ^ 2 * A.K.B₃ * a) ∧
      EqOnBondsIn Y d.U.toConfig V.toConfig := by
  by_cases hU : SupportField.restrict d.W.sites d.U = 1
  · refine ⟨C.eM, C.eM_le_mT, 27, ℓ.toDomainSeq, univ, 1, le_rfl, by norm_num, hX,
      subset_univ _, one_mem_regularFields (mul_nonneg (mul_nonneg (by positivity)
        A.K.B₃_nonneg) ha), fun e he ↦ ?_⟩
    exact congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ))
      (congrFun hU ⟨e, bondsIn_mono h.support he⟩)
  · have hXD : X ⊆ d.D.Ω j := fun x hx ↦ by
      have h₁ : j ≤ ℓ.toDomainSeq.toDomSeq.sc x :=
        (ℓ.toDomainSeq.toDomSeq.mem_iff x j).1 (ℓ.toDomainSeq.mem_toDomSeq_Ω.2 (hX hx))
      exact d.D.mem_toDomSeq_Ω.1 ((d.D.toDomSeq.mem_iff x j).2
        ((le_min hjm h₁).trans (h.layers x (hXY hx))))
    refine ⟨d.e, d.he, R, d.D.truncate j, d.W.sites, d.U, h.large hU, NeZero.pos R, ?_, ?_,
      h.mem_regularFields_truncate hK (hjn.trans ℓ.ord_le) ha hαa hc hs, .refl _ _⟩
    · rwa [DomainSeq.truncate_Ω_of_le le_rfl]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · -- the collar of the root
      have hsupp : X ⊆ ℓ.support := by
        rcases Nat.eq_zero_or_pos j with h₀ | h₀
        · exact hX₀ h₀
        · exact hX.trans ((ℓ.toDomainSeq.Ω_anti h₀).trans (ℓ.Ω_one_subset_support (by omega)))
      rw [show j - 1 = 0 by omega, pow_zero, mul_one]
      exact (siteNbhd_mono (subset_inter hXY hsupp)
        (Nat.le_mul_of_pos_right _ C.L_pos)).trans (h.reading hU)
    · -- the separation of the domains
      refine fun x hx ↦ ((d.D.Ω_anti (by omega : 1 ≤ j - 1)).trans d.W.Ω_one_subset) ?_
      obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
      refine (d.D.sep (j - 1) (by omega) (by have := ℓ.ord_le; omega)).mem_of_dinf_le
        (Nat.succ_pos _) (show y ∈ d.D.Ω (j - 1 + 1) by
          rw [Nat.sub_add_cancel (by omega)]; exact hXD hy) (hxy.trans ?_)
      rw [mul_assoc]
      exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos (h.large hU))).trans
        (Nat.le_mul_of_pos_left _ (NeZero.pos R))).trans (Nat.le_succ _)

end Root

/-- **The inputs of `lem:sets-in-spaces` at a minimiser root** (Core `lem:sets-in-spaces`,
`prop:lower-scale-chain`, `def:evaluation-pairs`(i)): for a block size which is not too small and
every radius `0 < α₀ ≤ a` of the spaces there is an `η > 0` such that on a part `X ⊆ Ω_j`, `j ≤ m`,
of the set of an admissible root the gauges of the boxes and the derived charts exist at every pair
whose configuration is `e^{ia₀A'}U^u`, where `U` is the base of the root, `u` a gauge transformation
with values in `G`, and `a_j‖A'‖ ≤ c α₀`, if the plaquette number `α_j` of the root is at most `x`
with `2L²B₃ x ≤ η`. -/
theorem exists_hasLowerRegularGauges_minimiserRoot [ConnectedSpace G.carrier] {L : ℕ} (hL : 9 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) :
    ∃ (m₀ : ℕ) (a c : ℝ), 0 < a ∧ 0 < c ∧ ∀ {eM : ℕ}, m₀ ≤ eM → ∀ {α₀ : ℝ}, 0 < α₀ → α₀ ≤ a →
      ∃ η : ℝ, 0 < η ∧ ∀ {C : CubeSystem}, C.L = L → C.eM = eM →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ →
      ∀ {A : ConstructionNumbers C G}, A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG →
      ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot A R} {n m : ℕ} {ℓ : Label C n}
        {Y : Finset (Site C.size)}, d.IsAdmissible ℓ m Y →
      ∀ {j : ℕ}, j ≤ m → j ≤ n → ∀ {X : Finset (Site C.size)}, X ⊆ Y → X ⊆ ℓ.Ω j →
        (j = 0 → X ⊆ ℓ.support) →
      ∀ {x : ℝ}, 0 ≤ x → d.α j ≤ x → (C.L : ℝ) ^ 2 * x ≤ regAvgSmallConst G A.boundary.r C.L →
        2 * ((C.L : ℝ) ^ 2 * x) ≤ A.K.εStar A.Kd A.boundary.eMc →
        2 * (C.L : ℝ) ^ 2 * A.K.B₃ * x ≤ η →
      ∀ (u : Site C.size → G.carrier) {q : PairOn N X} {A' : Form1 N C.size},
        (∀ b : bondsIn X, q.U b = expU ((Complex.I * C.spacing 0) • A' b.1.1 b.1.2) *
          (d.U.gauge u b.1.1 b.1.2).val) →
        (∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) →
        (∀ b ∈ bondsIn X, C.spacing j * ‖A' b.1 b.2‖ ≤ c * α₀) →
          HasLowerRegularGauges Pp j q (SupportField.restrict X (d.U.gauge u)) α₀ := by
  obtain ⟨m₀, a, c, ha, hc, H⟩ := exists_hasLowerRegularGauges_of_mem_regularFields (G := G)
    G.lieInput_of_compactSpace hL hP₀
  refine ⟨m₀, a, c, ha, hc, fun {eM} heM {α₀} hα₀ hα₀a ↦ ?_⟩
  obtain ⟨η, hη, H⟩ := H heM hα₀ hα₀a
  refine ⟨η, hη, ?_⟩
  intro C hCL hCe Pp hPp A hK R _ d n m ℓ Y h j hjm hjn X hXY hX hX₀ x hx hαx hc' hs hxη u q A' hq
    hA hAs
  obtain ⟨e, he, T, D, W, V, heM', hT, hXD, hXW, hV, hUV⟩ :=
    h.exists_regularField_order hK hjm hjn hXY hX hX₀ hx hαx hc' hs
  have hV' := gauge_mem_regularFields (regularFields_mono hxη hV) u
  -- the transform of the base and that of the regular field agree on the bonds of `X`
  have hE (b) (hb : b ∈ bondsIn X) :
      ((SupportField.restrict W V).gauge u).extend 1 b.1 b.2 = d.U.gauge u b.1 b.2 := by
    have h₁ : b ∈ bondsIn W := bondsIn_mono ((subset_siteNbhd _ _).trans hXW) hb
    have h₂ : V b.1 b.2 = d.U b.1 b.2 :=
      Subtype.ext (hUV b (bondsIn_mono hXY hb)).symm
    rw [SupportField.extend_of_mem _ _ h₁]
    change u _ * V b.1 b.2 * _ = u _ * d.U b.1 b.2 * _
    rw [h₂]
  have hres : SupportField.restrict X (((SupportField.restrict W V).gauge u).extend 1) =
      SupportField.restrict X (d.U.gauge u) := funext fun b ↦ hE b.1 b.2
  rw [← hres]
  exact H hCL hCe Pp hPp heM' hT (by have := ℓ.ord_le; omega) hXD hXW hV'
    (fun b ↦ by rw [hq b, hE b.1 b.2]) hA hAs

/-- **The regular part of a cell at a minimiser root** (Core `prop:lower-scale-chain`, "The cell
terms"; `lem:sets-in-spaces`): for every radius `0 < α₀ ≤ a` of the spaces of the regular terms, a
pair of the constructions whose real part agrees on the regular part `Q_*(□) ∩ Λ_j` of a cell with
the base of an admissible root, or with its transform by a gauge transformation with values in `G`,
lies there in the space of `def:pair-space`, if the plaquette number `α_j` of the root and the radii
of the constructions are small against `α₀`. -/
theorem exists_mem_lowerRegular_minimiserRoot [ConnectedSpace G.carrier] {L : ℕ} (hL : 9 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) :
    ∃ (m₀ : ℕ) (a c : ℝ), 0 < a ∧ 0 < c ∧ ∀ {eM : ℕ}, m₀ ≤ eM → ∀ {α₀ : ℝ}, 0 < α₀ → α₀ ≤ a →
      ∃ η : ℝ, 0 < η ∧ ∀ {C : CubeSystem}, C.L = L → C.eM = eM →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ →
      ∀ {A : ConstructionNumbers C G}, A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG →
      ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot A R} {n m : ℕ} {ℓ : Label C n}
        {Y : Finset (Site C.size)}, d.IsAdmissible ℓ m Y →
      ∀ {j : ℕ} (hj : j ≤ C.k) (b : (C.pi j hj).Idx), 1 ≤ j → j ≤ m → j ≤ n →
        ℓ.lowerCellCube hj b ⊆ Y →
      ∀ {x : ℝ}, 0 ≤ x → d.α j ≤ x → (C.L : ℝ) ^ 2 * x ≤ regAvgSmallConst G A.boundary.r C.L →
        2 * ((C.L : ℝ) ^ 2 * x) ≤ A.K.εStar A.Kd A.boundary.eMc →
        2 * (C.L : ℝ) ^ 2 * A.K.B₃ * x ≤ η →
      ∀ {Pe : Type*} (T : TermAction N C Pe) {B : TermArgument N C.size Pe}
        {D : ℕ → Set (Finset (Site C.size))} {r : EvaluationRadii} {𝓚 : ConstructionClasses C G}
        {o : ℕ∞} {κ : ConstructionKind} {U : SupportField G Y} {F : Form1 N C.size} {α₁ : ℝ},
        IsConstructionPair Pp D r 𝓚 o κ ℓ.Ω j Y (B.pairOn Y) U F → r.ρ₀ j ≤ α₀ → r.ρ₁ j ≤ α₁ →
        r.ρ₁ j ≤ c * α₀ → ∀ u : Site C.size → G.carrier,
        (∀ e ∈ bondsIn (ℓ.lowerCellCube hj b ∩ ℓ.Λ j),
          U.extend 1 e.1 e.2 = d.U.gauge u e.1 e.2) →
          B.pairOn _ ∈ pairSpace Pp j (T.termSites ℓ (.cell j hj b) ∩ ℓ.Λ j) α₀ α₁ α₀ := by
  obtain ⟨m₀, a, c, ha, hc, H⟩ := exists_hasLowerRegularGauges_minimiserRoot (G := G) hL hP₀
  refine ⟨m₀, a, c, ha, hc, fun {eM} heM {α₀} hα₀ hα₀a ↦ ?_⟩
  obtain ⟨η, hη, H⟩ := H heM hα₀ hα₀a
  refine ⟨η, hη, ?_⟩
  intro C hCL hCe Pp hPp A hK R _ d n m ℓ Y h j hj b hj₁ hjm hjn hY x hx hαx hc' hs hxη Pe T B D r
    𝓚 o κ U F α₁ hp h₀ h₁ h₁' u hU
  have hX : ℓ.lowerCellCube hj b ∩ ℓ.Λ j ⊆ ℓ.Ω j := inter_subset_right.trans (ℓ.Λ_subset_Ω j)
  refine hp.mem_pairSpace_of_forall_hasLowerRegularGauges (inter_subset_left.trans hY) hX h₀ h₁
    fun q A' hq hA hAs ↦ ?_
  change HasLowerRegularGauges Pp j q
    (SupportField.restrict (ℓ.lowerCellCube hj b ∩ ℓ.Λ j) (U.extend 1)) α₀
  rw [show SupportField.restrict (ℓ.lowerCellCube hj b ∩ ℓ.Λ j) (U.extend 1) =
    SupportField.restrict _ (d.U.gauge u) from funext fun e ↦ hU e.1 e.2]
  exact H hCL hCe Pp hPp hK h hjm hjn (inter_subset_left.trans hY) hX (by omega) hx hαx hc' hs hxη u
    (fun e ↦ by rw [hq e, hU e.1 e.2]) hA fun e he ↦ (hAs e he).trans h₁'

/-- **The regular part of a cell at the minimiser roots of the runs, with the radii of the
tube** (Core `prop:lower-scale-chain`, "The cell terms"; `lem:sets-in-spaces`,
`def:evaluation-pairs`(i)): for a block size which is not too small and all radii `0 < α₀ ≤ a`,
`α₁ > 0` of the spaces, uniformly for small `γ`, a pair of the constructions with the radii
`TubeSetting.backgroundRadii` whose real part agrees on the regular part `Q_*(□) ∩ Λ_j` of a cell
with the base of an admissible root of the run, or with its transform by a gauge transformation with
values in `G`, lies there in the space of `def:pair-space`.  No condition on the plaquettes and on
the radii remains. -/
theorem exists_eventually_mem_lowerRegular_minimiserRoot_tubeRadii [ConnectedSpace G.carrier]
    {L : ℕ} [NeZero L] (hL : 9 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L}
    (hP₀ : P₀.Good) :
    ∃ (m₀ : ℕ) (a : ℝ), 0 < a ∧ ∀ (C : PreCouplingConstants L), m₀ ≤ C.m →
      ∀ (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
        (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds) {α₀ α₁ : ℝ}, 0 < α₀ → α₀ ≤ a →
        0 < α₁ → ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
          (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
          {f CJ cE : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE),
        ∀ Pp : PairSpaceParams N Z.setting.cubeSystem G, Pp.setting.consts.SameNumbers P₀ →
        ∀ {R : ℕ} [NeZero R]
          {d : MinimiserRoot (Z.constructionNumbers (Z.setting.backgroundRadii hf hJ hc) b) R}
          {n m : ℕ} {ℓ : Label Z.setting.cubeSystem n}
          {Y : Finset (Site Z.setting.cubeSystem.size)}, d.IsAdmissible ℓ m Y →
        ∀ {j : ℕ} (hj : j ≤ Z.k) (q : (Z.setting.cubeSystem.pi j hj).Idx), 1 ≤ j → j ≤ m → j ≤ n →
          ℓ.lowerCellCube hj q ⊆ Y →
        ∀ {Pe : Type*} (T : TermAction N Z.setting.cubeSystem Pe)
          {B : TermArgument N Z.setting.cubeSystem.size Pe}
          {D : ℕ → Set (Finset (Site Z.setting.cubeSystem.size))}
          {𝓚 : ConstructionClasses Z.setting.cubeSystem G} {o : ℕ∞} {κ : ConstructionKind}
          {U : SupportField G Y} {F : Form1 N Z.setting.cubeSystem.size},
          IsConstructionPair Pp D (Z.setting.backgroundRadii hf hJ hc) 𝓚 o κ ℓ.Ω j Y (B.pairOn Y)
            U F → ∀ u : Site Z.setting.cubeSystem.size → G.carrier,
          (∀ e ∈ bondsIn (ℓ.lowerCellCube hj q ∩ ℓ.Λ j),
            U.extend 1 e.1 e.2 = d.U.gauge u e.1 e.2) →
            B.pairOn _ ∈ pairSpace Pp j (T.termSites ℓ (.cell j hj q) ∩ ℓ.Λ j) α₀ α₁ α₀ := by
  obtain ⟨m₀, a, c, ha, hc₀, H⟩ := exists_mem_lowerRegular_minimiserRoot (G := G) hL hP₀
  refine ⟨m₀, a, ha, fun C hm₀ P eMc O Hc b α₀ α₁ hα₀ hα₀a hα₁ ↦ ?_⟩
  obtain ⟨η, hη, H⟩ := H hm₀ hα₀ hα₀a
  filter_upwards [eventually_exists_le_plaquettes_minimiserRoot C P eMc O Hc b hη,
    ParameterConstants.TubeSetting.eventually_backgroundRadii_le C hα₀
      (lt_min hα₁ (mul_pos hc₀ hα₀))] with γ hplaq hrad
  intro hγ Z f CJ cE hf hJ hc Pp hPp R _ d n m ℓ Y h j hj q hj₁ hjm hjn hY Pe T B D 𝓚 o κ U F hp u
    hU
  obtain ⟨x, hx, hαx, h₁, h₂, h₃⟩ := hplaq hγ Z _ h j hj
  obtain ⟨h₄, h₅⟩ := hrad hγ Z.setting hf hJ hc j
  exact H (C := Z.setting.cubeSystem) rfl rfl Pp hPp Z.isMinimalOrbit h hj q hj₁ hjm hjn hY hx hαx
    h₁ h₂ h₃ T hp h₄ (h₅.trans (min_le_left _ _)) (h₅.trans (min_le_right _ _)) u hU

/-! ### The numbers at the backgrounds -/

namespace ZeroCouplingSetting.ForallWLConstructionsBelow

variable {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
  {C : PreCouplingConstants L} {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {R : P.WLConstruction T → Prop}

/-- **A property of all tube settings for small `γ` holds at every construction of [WL]** ([WL]
`app:constants`, stage 6): the constants of a construction are the given ones at its coupling, and
any bound `γ_♯` serves. -/
theorem of_eventuallyForallTubeSettings {p : (PC : ParameterConstants L) → PC.TubeSetting → Prop}
    (h : C.EventuallyForallTubeSettings p) :
    P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦ ∀ S : w.PC.TubeSetting, p w.PC S := by
  refine ⟨.const 1 one_pos, ?_⟩
  filter_upwards [h] with γ h w hw _ _
  obtain ⟨hγ, heq⟩ := hw.exists_PC_eq
  rw [heq]
  exact h hγ

end ZeroCouplingSetting.ForallWLConstructionsBelow

/-- **The regular part of a cell at the backgrounds, with the numbers of the construction** (Core
`prop:lower-scale-chain`, "The cell terms"; `lem:sets-in-spaces`; [WL] `app:conditions`, stage 3):
beyond a threshold of the constants and uniformly for small `γ`, a pair of the constructions with
the radii `TubeSetting.backgroundRadii` whose real part agrees on the regular part `Q_*(□) ∩ Λ_j` of
a cell with the background of a term, or with its transform by a gauge transformation with values in
`G`, lies there in the space of `def:pair-space` with the radii `ᾱ₀`, `ᾱ₁` of the regular terms.
The conditions `ᾱ₀ ≤ a`, `ρ_{0,j} ≤ α₀` and `ρ_{1,j} ≤ c α₀` of
`exists_eventually_mem_lowerRegular_background` hold, the first since `M ᾱ₀` is small for a large
block size `M`. -/
theorem exists_eventually_mem_lowerRegular_background_tubeRadii (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) [NeZero L]
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc _ ↦
      ∀ R : P.WLConstruction T → Prop, P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦
        ∀ S : w.PC.TubeSetting, ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (n : ℕ)
          (hn : n ≤ S.k) (p : CoreTerm S.cubeSystem G n),
          p ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term →
          ∀ y ∈ p.history, p.testFunction (w.runFamily.runData S).c y ≠ 0 →
          ∀ Pp : PairSpaceParams N S.cubeSystem G, Pp.setting.consts.SameNumbers P₀ →
          ∀ {f CJ cE : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE),
          ∀ {j : ℕ} (hj : j ≤ S.k) (b : (S.cubeSystem.pi j hj).Idx), 1 ≤ j → j ≤ n →
          ∀ {Pe : Type} (Φ : TermAction N S.cubeSystem Pe)
            {A : TermArgument N S.cubeSystem.size Pe}
            {D : ℕ → Set (Finset (Site S.cubeSystem.size))}
            {𝓚 : ConstructionClasses S.cubeSystem G} {o : ℕ∞} {κ : ConstructionKind}
            {Y : Finset (Site S.cubeSystem.size)} {U : SupportField G Y}
            {F : Form1 N S.cubeSystem.size},
            IsConstructionPair Pp D (S.backgroundRadii hf hJ hc) 𝓚 o κ p.label.Ω j Y (A.pairOn Y)
              U F → p.label.lowerCellCube hj b ⊆ Y → ∀ u : Site S.cubeSystem.size → G.carrier,
            (∀ e ∈ bondsIn (p.label.lowerCellCube hj b ∩ p.label.Λ j),
              U.extend 1 e.1 e.2 = ((p.background y).gauge u).extend 1 e.1 e.2) →
              A.pairOn _ ∈ pairSpace Pp j (Φ.termSites p.label (.cell j hj b) ∩ p.label.Λ j)
                T.ᾱ₀ T.ᾱ₁ T.ᾱ₀ := by
  obtain ⟨a, c, ha, hc, H⟩ := exists_eventually_mem_lowerRegular_background G L hP₀
  -- the radius `ᾱ₀` is at most `a` beyond a threshold of the block size
  obtain ⟨Θ, hΘ⟩ := WLConstantConditions.exists_wlThresholds_mul_ᾱ₀_le 1 ha
  have hrad : ForallWLConstantsBeyond G L fun _ T _ _ _ _ _ ↦ T.ᾱ₀ ≤ a :=
    ⟨fun _ ↦ Θ, .of_forall fun P T C _ eMc O Hc K h hadm ↦ by
      have h₁ := hΘ h hadm
      rw [one_mul] at h₁
      exact (le_mul_of_one_le_left T.ᾱ₀_pos.le (one_le_pow₀ C.one_lt_cast_L.le)).trans h₁⟩
  refine (H.and hrad).mono ?_
  intro P T C eMc O Hc K _ ⟨H, hle⟩ R
  refine ((H T.ᾱ₀ T.ᾱ₀_pos hle R).and (.of_eventuallyForallTubeSettings
    (ParameterConstants.TubeSetting.eventually_backgroundRadii_le C T.ᾱ₀_pos
      (lt_min T.ᾱ₁_pos (mul_pos hc T.ᾱ₀_pos))))).mono ?_
  intro w _ ⟨H, hr⟩ S β x n hn p hmem y hy hχ Pp hPp f CJ cE hf hJ hcE j hj b hj₁ hjn Pe Φ A D 𝓚 o κ
    Y U F h hY u hU
  obtain ⟨h₀, h₁⟩ := hr S hf hJ hcE j
  exact H S β x n hn p hmem y hy hχ Pp hPp hj b hj₁ hjn Φ h hY h₀ (h₁.trans (min_le_left _ _))
    (h₁.trans (min_le_right _ _)) u hU

end CoreLean.WilsonLoop

end
