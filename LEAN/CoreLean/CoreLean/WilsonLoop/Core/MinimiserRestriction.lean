module

public import CoreLean.WilsonLoop.Core.ComplexComparisonExistence
public import CoreLean.WilsonLoop.Core.MinimiserAverageRows

/-!
# The restriction of a minimiser at complex data (`prop:third-inside`)

Let `{Ω_i}` be a sequence of domains with the support `W`, and `{Ω'_i}` one with smaller domains
and a support `W' ⊆ W`.  The minimiser `c(B)` of the first sequence at the data `e^{iB}𝖣`, formed
about the minimiser `c^r` of regular data `𝖣` of `G`, has on the layers of the second sequence the
averages `e^{iB_+(B)}` times those of `c^r`.  For `B` with values in `𝔤` its restriction to `W'` is
the minimiser of the second sequence for its own averages, by `prop:comparison`(i), and so it is
`(e^{ia₀𝓗'(B_+(B))}c^r)^{w(B_+(B))}` on `W'`, by (ii) and (iii).  Both sides are holomorphic in
`B`, so that this holds for `B` with values in `𝔤^c` too.  The Core calls this argument the
*restriction* of a minimiser at complex data.

## Main statements

* `IsSupportedComparisonOn.eqOnBondsIn_of_isCritical`: the family of `prop:comparison` is the move
  between two minimisers in the axial gauge.
* `IsSupportedComparisonOn.isComplexComparisonMove_family`: a move by this family extends from the
  rows with values in `𝔤` to those with values in `𝔤^c`.
* `MinimiserConstants.IsMinimalOrbit.exists_restrictionFamily`: the restriction of a minimiser at
  complex data is a move of the restriction of the regular one, with the bounds of `eq:comparison`
  on the second sequence, by a form and a gauge transformation which are holomorphic in the data.

## References

* Core: `prop:third-inside` ("The third configuration on `Y_h`" and "The first identity"),
  `prop:comparison`, `lem:real-points`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational SequenceIndex AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales}
  {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The restriction -/

/-- **A small number for finitely many conditions**: for pairs `(a, b)` with `b > 0` there is one
`c > 0` with `a c ≤ b` for all of them. -/
theorem exists_pos_forall_mul_le (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, 0 < p.2) :
    ∃ c > (0 : ℝ), ∀ p ∈ l, p.1 * c ≤ p.2 := by
  have h : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p ∈ l, p.1 * c ≤ p.2 := by
    refine (List.finite_toSet l).eventually_all.2 fun p hp ↦ ?_
    have h : Filter.Tendsto (fun c : ℝ ↦ p.1 * c) (nhds 0) (nhds 0) := by
      simpa using (continuous_const_mul p.1).tendsto 0
    exact (tendsto_nhdsWithin_of_tendsto_nhds h).eventually_le_const (hl p hp)
  exact (eventually_mem_nhdsWithin.and h).exists

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

open Lattices PairConcrete in
/-- **The family of `prop:comparison` is the move between two minimisers in the axial gauge**
(Core, `prop:comparison`(i)–(iii), as used in the proof of `prop:third-inside`): let `(φ, w)` be the
family of the proposition at a minimal configuration `V` which is in the axial gauge of `D`, and let
`F` be a gauge field in the axial gauge which is critical on `W` for the averages `e^{iB}` times
those of `V`.  Then `F = (e^{ia₀φ(B)}V)^{w(B)}` on the bonds in `W`. -/
theorem _root_.CoreLean.RetainedVariational.IsSupportedComparisonOn.eqOnBondsIn_of_isCritical
    {W : Finset (Site S.size)} {V F : GField G S.size} {Q : ComparisonConstants}
    {Ω : Set (Tor (ellT S.L S.mT))}
    {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (LBond D.toSeqDom → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN}
    (hφ : IsSupportedComparisonOn D.toSeqDom hG
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) Ω
      ((Data.averages hr V).toLayer D) (V.toConfig.cast D.size_eq_N0) Q φ w)
    (hmin : IsMinimal hr D W hG Q.a₀ (Data.averages hr V) (SupportField.restrict W V))
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.HasCollar W) (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) Q.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
    (hB : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ)
    (hV : D.IsAxialGauge (TransportRule.mean S hr hG) hr V)
    (hF : D.IsAxialGauge (TransportRule.mean S hr hG) hr F)
    (hcrit : IsCritical hr D W hG Q.a₀ (Data.expMul hG B (Data.averages hr V))
      (SupportField.restrict W F)) :
    EqOnBondsIn W F.toConfig ((moveC V.toConfig ((S.spacing 0 : ℂ) •
      Form1.cast D.size_eq_N0.symm (φ (D.lieRows hG B)))).gauge
        fun x ↦ w (D.lieRows hG B) (x.cast D.size_eq_N0)) := by
  intro c hc'
  obtain ⟨hH, hw, hmove⟩ := hφ.isComparisonMove hmin hRM hW hc hr1 hB
  have hres := hmove.restrict_eq_of_mem_orbit hW.containsΩOneBonds hV hF
    ((hmove.isCritical_iff _).1 hcrit)
  exact congrArg (fun F ↦ ((F ⟨c, hc'⟩ : G.carrier) : GLN)) hres

omit [NeZero R] in
open Lattices PairConcrete in
/-- **A move by the family of `prop:comparison` extends from the real to the complex rows** (Core,
`prop:third-inside`, "The first identity"; `lem:real-points`(i)): let `(φ, w)` be the family of the
proposition at `V` for the sequence `D'`, let `ρ'(b)` be rows on the layers of `D'` and `U(b)` a
configuration, both holomorphic in the rows `b` of `𝔤^c` with `‖b‖ ≤ s`, and let
`U(b) = (e^{ia₀φ(ρ'(b))}V)^{w(ρ'(b))}` on the bonds in `W` for the rows `b` of `𝔤`.  Then the
identity holds for all `b`, with the first line of `eq:comparison`, and the form and the
transformation are holomorphic in `b`. -/
theorem _root_.CoreLean.RetainedVariational.IsSupportedComparisonOn.isComplexComparisonMove_family
    {W : Finset (Site S.size)} {V : GField G S.size} {Q : ComparisonConstants}
    {Ω : Set (Tor (ellT S.L S.mT))}
    {φ : (LBond D'.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D'.toSeqDom)}
    {w : (LBond D'.toSeqDom → Mat) → Site (SequenceAverages.N0 D'.toSeqDom) → GLN}
    (hφ : IsSupportedComparisonOn D'.toSeqDom hG
      (Site.cast D'.size_eq_N0 '' (W : Set (Site S.size))) Ω
      ((Data.averages hr V).toLayer D') (V.toConfig.cast D'.size_eq_N0) Q φ w)
    {ι : Type*} [Fintype ι] {s : ℝ} {ρ' : (ι → Mat) → LBond D'.toSeqDom → Mat}
    {U : (ι → Mat) → Config N S.size}
    (hρan : AnalyticOnNhd ℂ ρ' (rowPolydiscC G ι s))
    (hρ : ∀ b ∈ rowPolydiscC G ι s, ρ' b ∈ rowPolydiscC G (LBond D'.toSeqDom) Q.ρ)
    (hU : ∀ c ∈ bondsIn W, AnalyticOnNhd ℂ (fun b ↦ (U b c.1 c.2 : Mat)) (rowPolydiscC G ι s))
    (hreal : ∀ b ∈ rowPolydisc G ι s, EqOnBondsIn W (U b) ((moveC V.toConfig
      ((S.spacing 0 : ℂ) • Form1.cast D'.size_eq_N0.symm (φ (ρ' b)))).gauge
        fun x ↦ w (ρ' b) (x.cast D'.size_eq_N0))) :
    AnalyticOnNhd ℂ (fun b ↦ Form1.cast D'.size_eq_N0.symm (φ (ρ' b))) (rowPolydiscC G ι s) ∧
      (∀ x, AnalyticOnNhd ℂ (fun b ↦ (w (ρ' b) (Site.cast D'.size_eq_N0 x) : Mat))
        (rowPolydiscC G ι s)) ∧
      ∀ b ∈ rowPolydiscC G ι s, IsComplexComparisonMove D' W V Q.δ₂ (2 * Q.B₆) Q.Ctm (ρ' b) (U b)
        (Form1.cast D'.size_eq_N0.symm (φ (ρ' b))) fun x ↦ w (ρ' b) (x.cast D'.size_eq_N0) := by
  have hd := D'.size_eq_N0
  have hHan : AnalyticOnNhd ℂ (fun b ↦ Form1.cast hd.symm (φ (ρ' b))) (rowPolydiscC G ι s) :=
    fun b hb ↦ ((Form1.castL (N := N) hd.symm).analyticAt _).comp_of_eq
      ((hφ.analyticOnNhd _ (hρ b hb)).comp_of_eq (hρan b hb) rfl) rfl
  have hwan (x) : AnalyticOnNhd ℂ (fun b ↦ (w (ρ' b) x : Mat)) (rowPolydiscC G ι s) :=
    fun b hb ↦ (hφ.analyticOnNhd_gauge x _ (hρ b hb)).comp_of_eq (hρan b hb) rfl
  refine ⟨hHan, fun x ↦ hwan _, fun b hb ↦ ⟨hφ.hasComparisonBounds (hρ b hb),
    fun c hc ↦ Units.ext ?_, fun μ x ↦ ?_, fun x ↦ hφ.gauge_mem_complexified _ (hρ b hb) _⟩⟩
  · refine eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (hU c hc) (fun b hb ↦ ?_)
      (fun b hb ↦ congrArg Units.val (hreal b hb c hc)) hb
    exact Config.analyticAt_gauge_apply_of_analyticAt (AverageHolo.analyticAt_moveC_apply
      (fun _ _ ↦ analyticAt_const) ((hHan b hb).fun_const_smul (c := (S.spacing 0 : ℂ))))
      (fun x ↦ hwan _ b hb) c.1 c.2
  · rw [Form1.cast_apply_eq]
    exact hφ.mem_lieC _ (hρ b hb) _ _

/-- The restriction family with the gauge fixed on layer zero (Core, `prop:third-inside`,
`def:landau-gauge`). Admissibility gives this at real rows and analyticity extends it to the
complex polydisc. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_restrictionFamily_gauge
    (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) {B₆ : ℝ} (hB₆ : 0 ≤ B₆) :
    ∃ ϱ c Kh : ℝ, 0 < c ∧ 0 ≤ Kh ∧ ∀ ⦃S : Scales⦄, 2 ≤ S.mT →
      ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄, K.Fits D →
      ∀ ⦃e' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ ⦃R' : ℕ⦄ [NeZero R'] ⦃D' : DomainSeq S e' he' R'⦄, K.Fits D' →
      ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ ⦃heM₁ heM₁' : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂)
        (W' : D'.Support K.eM₁ heM₁' K.R₂), W'.sites ⊆ W.sites →
      ∀ ⦃a s : ℝ⦄, 0 ≤ a → a ≤ c → 0 ≤ s → s ≤ c → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      Z.bound = B₆ → s ≤ Z.radius →
      ∃ (H : (LBond D.toSeqDom → Mat) → Form1 N S.size)
        (w : (LBond D.toSeqDom → Mat) → Site S.size → GLN),
        AnalyticOnNhd ℂ H (rowPolydiscC G (LBond D.toSeqDom) s) ∧
        (∀ x, AnalyticOnNhd ℂ (fun b ↦ (w b x : Mat)) (rowPolydiscC G (LBond D.toSeqDom) s)) ∧
        (∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ x ∉ D'.Ω 1, w b x = 1) ∧
        ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
          D.IsComplexAxialMinimiserDefined hG W.sites K.a₀v Z.data Z.field Z.radius Z.bound
            (retainedBackgroundMovedData (Z.data.toLayer D) b) ∧
          D'.averageRows W'.sites (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius
            Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) Z.field.toConfig ∈
              rowPolydiscC G (LBond D'.toSeqDom) (Kh * ‖b‖) ∧
          (∀ j (hj : j ≤ S.k) (b' : Fin 4 × Site (S.cellNum j)) (hbD : b' ∈ D.layerBonds j hj),
            b' ∈ D'.layerBonds j hj → b' ∈ S.bondsWithin j hj W'.sites →
              bondRows (S.complexAverages (D.complexAxialMinimiser hG W.sites Z.data Z.field
                Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) j)
                  (S.complexAverages Z.field.toConfig j) b' = b (D.toLBond hj b' hbD)) ∧
          IsComplexComparisonMove D' W'.sites ((SupportField.restrict W.sites Z.field).extend 1)
            Q.δ₂ (2 * Q.B₆) Q.Ctm
            (D'.averageRows W'.sites (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius
              Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) Z.field.toConfig)
            (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
              (retainedBackgroundMovedData (Z.data.toLayer D) b)) (H b) (w b) := by
  classical
  have hR₂ : 2 * L ≤ K.R₂ := by have := K.twentyOne_mul_le_R₂; omega
  have hB₃ := K.B₃_pos
  by_cases hodd : Odd L ∧ 3 ≤ L
  swap
  · -- there are no sequences of such a scale factor
    exact ⟨0, 1, 0, one_pos, le_rfl, fun S _ _ _ _ _ _ hD ↦
      absurd ⟨hD.L_eq ▸ S.odd_L, hD.L_eq ▸ S.three_le_L⟩ hodd⟩
  obtain ⟨cr, Kh, hcr, hKh, hrows⟩ := DomainSeq.exists_averageRows_complexAxialMinimiser hG L hB₆
  obtain ⟨cA, CA, hcA, hCA, hCAa, hA⟩ := hK.exists_data_of_mem_rowPolydisc
  obtain ⟨ϱ₁, _, _, horbit⟩ := hQ.exists_isComparisonMove_and_mem_orbit hR₂
  obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₉, h₁₀, h₁₁⟩ : ∃ c > (0 : ℝ), c ≤ cr ∧ c ≤ cA ∧
      CA * c ≤ K.a₁v ∧ K.B₃ * CA * c ≤ Q.a₀ ∧
      (L : ℝ) ^ 2 * K.B₃ * CA * c ≤ regAvgSmallConst G r L ∧
      2 * (L : ℝ) ^ 2 * K.B₃ * CA * c ≤ Q.εMax ∧ K.B₃ * CA * c ≤ cr ∧
      Kh * c ≤ Q.ρ ∧ c ≤ 1 / 2 ∧ Kh * c ≤ 1 / 4 := by
    have hc₀ := regAvgSmallConst_pos G hr.pos (by omega : 0 < L)
    simpa using exists_pos_forall_mul_le [(1, cr), (1, cA), (CA, K.a₁v), (K.B₃ * CA, Q.a₀),
      ((L : ℝ) ^ 2 * K.B₃ * CA, regAvgSmallConst G r L), (2 * (L : ℝ) ^ 2 * K.B₃ * CA, Q.εMax),
      (K.B₃ * CA, cr), (Kh, Q.ρ), (1, 1 / 2), (Kh, 1 / 4)]
        (by simp [hcr, hcA, hc₀, K.a₁v_pos, Q.a₀_pos, Q.εMax_pos, Q.ρ_pos])
  refine ⟨max ϱ₁ (max Q.ϱ ((Lattices.SeqDom.torus L hodd.1 hodd.2).toContSeq.r1 (1 / 2) Q.δ₂)),
    c, Kh, hc, hKh, ?_⟩
  intro S hmT e he R _ D hD e' he' R' _ D' hD' hϱ hΩ heM₁ heM₁' W W' hW'W a s ha hac hs hsc Z hZ hZa
    hbd hrad
  obtain rfl : S.L = L := hD.L_eq
  subst hbd
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂, hϱ₃⟩ := hϱ
  have hM := hK.minimiserHyp hD W
  have hM' := hK.minimiserHyp hD' W'
  have hCA₀ : 0 < CA := by linarith
  -- the common constant of the regular data
  set m := CA * max a s with hm
  have hmax : max a s ≤ c := max_le hac hsc
  have hm₀ : 0 ≤ m := by positivity
  have hmc : m ≤ CA * c := mul_le_mul_of_nonneg_left hmax hCA₀.le
  have ham : a ≤ m := (le_max_left a s).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hBm : K.B₃ * m ≤ K.B₃ * CA * c := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmc hB₃.le
  have hBm₀ : 0 ≤ K.B₃ * m := by positivity
  have hm₁ : m ≤ K.a₁v := hmc.trans h₃
  have hLm : (S.L : ℝ) ^ 2 * (K.B₃ * m) ≤ (S.L : ℝ) ^ 2 * K.B₃ * CA * c :=
    (mul_le_mul_of_nonneg_left hBm (by positivity)).trans_eq (by ring)
  have hsetting {V₁ : Data G S} (hV₁ : IsRegularData hr D W.sites V₁ m) :=
    hK.isComparisonSetting_axialMinimiser hD hD' W W' hΩ hW'W (TransportRule.mean S hr hG)
      (Q := Q) hm₀ hm₁ (hBm.trans h₄) (hLm.trans h₅)
      ((mul_le_mul_of_nonneg_left hLm zero_le_two).trans (le_trans (le_of_eq (by ring)) h₆)) hV₁
  have hfields {V₁ : Data G S} (hV₁ : IsRegularData hr D W.sites V₁ m) :=
    hM.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hm₀ hm₁ hV₁
  have haxial {V₁ : Data G S} (hV₁ : IsRegularData hr D W.sites V₁ m) :
      D'.IsAxialGauge (TransportRule.mean S hr hG) hr ((axialMinimiser hr D W.sites hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v V₁).extend 1) :=
    (hM.isAxialGaugeOn_axialMinimiser _ (hV₁.mono hm₁)).isAxialGauge_extend hΩ
      hM.containsΩOneBonds.Ω_one_subset 1
  have hcol := hM.hasCollar
  have hcells (j) (hj : j ≤ S.k) (b') (hb' : b' ∈ D'.layerBonds j hj)
      (hbW : b' ∈ S.bondsWithin j hj W'.sites) :
      b' ∈ S.bondsMeeting j hj (D.Ω j) ∧ S.bondCells hj b' ⊆ W.sites :=
    ⟨Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hb').1.imp (hΩ j ·) (hΩ j ·)),
      (hM'.containsLayerBlocks j hj b' hb' (Scales.mem_bondsWithin.1 hbW).1
        (Scales.mem_bondsWithin.1 hbW).2).trans hW'W⟩
  have hZm := hZa.mono ham
  have hZfield := hZ.restrict_field
  replace hrows := hrows rfl hmT D hD.two_mul_L_le hcol hZ.isBase hBm₀ (hBm.trans h₇)
    (hZfield ▸ hfields hZm) D' hΩ hW'W hM'.containsLayerBlocks hrad (hsc.trans h₁)
  -- the family of the comparison at `c^r`
  obtain ⟨hmin, -, Ω, φ, w, hφ⟩ := hQ.holdsOnSupportsAt D' hD' heM₁' W' hϱ₂ (hsetting hZm)
  rw [← hZfield] at hmin hφ
  set V := (SupportField.restrict W.sites Z.field).extend 1 with hV
  set ρ' : (LBond D.toSeqDom → Mat) → LBond D'.toSeqDom → Mat := fun b ↦
    D'.averageRows W'.sites (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
      (retainedBackgroundMovedData (Z.data.toLayer D) b)) Z.field.toConfig with hρ'
  have hρQ {b : LBond D.toSeqDom → Mat} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
      ρ' b ∈ rowPolydiscC G (LBond D'.toSeqDom) Q.ρ :=
    rowPolydiscC_mono ((mul_le_mul_of_nonneg_left (hb.2.trans hsc) hKh).trans h₉) (hrows b hb).2.1
  -- the averages of `c^r`, and at rows with values in `𝔤` those of `c(b)`
  obtain ⟨hav₀, hdata⟩ := hA hD W ha (hac.trans h₂) (hsc.trans h₂) hZ hZa hrad
  replace hav₀ (j) (hj : j ≤ S.k) (b') (hb' : b' ∈ D'.layerBonds j hj)
      (hbW : b' ∈ S.bondsWithin j hj W'.sites) :=
    hav₀ j hj b' (hcells j hj b' hb' hbW).1 (hcells j hj b' hb' hbW).2
  -- the averages on a bond of a layer of both sequences are the data
  have hcommon (j) (hj : j ≤ S.k) (b' : Fin 4 × Site (S.cellNum j)) (hbD : b' ∈ D.layerBonds j hj)
      (hb' : b' ∈ D'.layerBonds j hj) (hbW : b' ∈ S.bondsWithin j hj W'.sites) :
      Set.EqOn (fun b ↦ ρ' b (D'.toLBond hj b' hb')) (fun b ↦ b (D.toLBond hj b' hbD))
        (rowPolydiscC G (LBond D.toSeqDom) s) := by
    refine eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG
      (fun b hb ↦ analyticAt_pi_iff.1 (hrows b hb).2.2.1 _)
      (fun b _ ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond D.toSeqDom ↦ Mat)
        (D.toLBond hj b' hbD)).analyticAt b) fun b hb ↦ ?_
    obtain ⟨_, -, -, -, -, h⟩ := hdata b hb (hrows b (rowPolydisc_subset_rowPolydiscC hb)).1
    exact (DomainSeq.averageRows_toLBond hj hb' hbW).trans
      (h j hj b' hbD (Scales.bondsWithin_mono hW'W hbW))
  -- the identity at rows with values in `𝔤`
  have hreal (b) (hb : b ∈ rowPolydisc G (LBond D.toSeqDom) s) :
      (∀ x ∉ D'.Ω 1, w (ρ' b) (x.cast D'.size_eq_N0) = 1) ∧ EqOnBondsIn W'.sites
      (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
        (retainedBackgroundMovedData (Z.data.toLayer D) b)) ((moveC V.toConfig ((S.spacing 0 : ℂ) •
          Form1.cast D'.size_eq_N0.symm (φ (ρ' b)))).gauge
            fun x ↦ w (ρ' b) (x.cast D'.size_eq_N0)) := by
    obtain ⟨-, hρb, -, hexp⟩ := hrows b (rowPolydisc_subset_rowPolydiscC hb)
    obtain ⟨V₁, -, hreg, hUU₁, hav₁, -⟩ :=
      hdata b hb (hrows b (rowPolydisc_subset_rowPolydiscC hb)).1
    -- so the rows of the averages have values in `𝔤`
    obtain ⟨B', hB', hBn', heq⟩ := DomainSeq.exists_lieRows_eq_averageRows hG hr
      ((mul_le_mul_of_nonneg_left (hb.2.trans hsc) hKh).trans h₁₁) hρb
      (fun j hj b' hb' hbW ↦ hav₁ j hj b' (hcells j hj b' hb' hbW).1 (hcells j hj b' hb' hbW).2)
      hav₀ hexp
    -- `c(b)` is the move of `c^r` for these rows, by the uniqueness in the axial gauge
    have hBQ (j b') := (hBn' j b').trans
      ((mul_le_mul_of_nonneg_left (hb.2.trans hsc) hKh).trans h₉)
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · change w (D'.averageRows W'.sites _ _) _ = 1
      rw [← hB']
      have hBt : D'.lieRows hG B' ∈ rowPolydisc G _ Q.ρ := mem_rowPolydisc.2
        ⟨DomainSeq.lieRows_mem_lie B', D'.norm_lieRows_le Q.ρ_pos.le hBQ⟩
      have hmem : (S.cells 0 (Nat.zero_le _)).cubeOf x ∈ D'.layer 0 (Nat.zero_le _) := by
        rw [D'.mem_layer, Scales.centre_cubeOf_zero, D'.Ω_zero]
        exact mem_sdiff.2 ⟨mem_univ x, hx⟩
      have h : w _ (SFCov.ups _ _ _ 0 (SequenceAverages.crd D'.toSeqDom 0 _)) = 1 :=
        hφ.admissible _ hBt ⟨_, (D'.mem_detSet_iff (Nat.zero_le _) _).2 hmem⟩
      rwa [D'.ups_crd_emb_centre (Nat.zero_le _), Scales.centre_cubeOf_zero] at h
    obtain ⟨_, _, _, hmove, horb⟩ := horbit D' hD' heM₁' W' hϱ₁ (hsetting hZm) (hsetting hreg) hBQ
      (hZfield ▸ heq)
    have h := hφ.eqOnBondsIn_of_isCritical hmin hD'.two_mul_L_le hM'.hasCollar hQ.a₀_le hϱ₃ hBQ
      (by rw [hV, hZfield]; exact haxial hZm) (haxial hreg)
      ((hZfield ▸ hmove).isCritical_iff _ |>.2 (hZfield ▸ horb))
    rw [hB'] at h
    exact (hUU₁.mono hW'W).trans h
  obtain ⟨hHan, hwan, hmove⟩ := hφ.isComplexComparisonMove_family
    (fun b hb ↦ (hrows b hb).2.2.1) (fun b hb ↦ hρQ hb)
    (fun c' hc' b hb ↦ (hrows b hb).1.analyticAt hcol.Ω_one_subset
      (retained_background_moved_data_analyticAt _ b) (bondsIn_mono hW'W hc'))
    (fun b hb ↦ (hreal b hb).2)
  refine ⟨_, _, hHan, hwan, ?_, fun b hb ↦ ⟨(hrows b hb).1, (hrows b hb).2.1,
    fun j hj b' hbD hb' hbW ↦ (DomainSeq.averageRows_toLBond hj hb' hbW).symm.trans
      (hcommon j hj b' hbD hb' hbW hb), hmove b hb⟩⟩
  intro b hb x hx
  apply Units.ext
  exact eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (hwan x) (fun _ _ ↦ analyticAt_const)
    (fun b hb ↦ congrArg Units.val ((hreal b hb).1 x hx)) hb

/-- **The restriction of a minimiser at complex data** (Core, `prop:third-inside`, "The third
configuration on `Y_h`" and "The first identity").  Where `thm:minimiser` holds at the numbers `K`
and `prop:comparison` at the numbers `Q`, there are for every bound `B₆` numbers `ϱ`, `c > 0` and
`K_h ≥ 0` with the following property.  Let `D` be a sequence of domains with the support `W`, and
let `D'` be a sequence with smaller domains, the support `W' ⊆ W` and `R'M' ≥ ϱ`.  Let `Z` be a
regular centre on `W`: data `𝖣^r` of `G`, regular with a constant `a ≤ c`, with their minimal
configuration `c^r` in the axial gauge, and the bound `B₆`; and let `s ≤ c` be at most its radius.
Then there are functions `H` and `w` of the rows `b` with values in `𝔤^c` and `‖b‖ ≤ s`,
holomorphic, such that for each `b` the minimiser `c(b)` at the data `e^{ib}𝖣^r` is defined, its
averages on the layers of `D'` in `W'` have rows `B_+(b)` in `𝔤^c` against those of `c^r`, with
`‖B_+(b)‖ ≤ K_h ‖b‖`, and `B_+(b) = b` on the bonds which are bonds of the same layer of both
sequences; and

`c(b) = (e^{ia₀H(b)}c^r)^{w(b)}`

on the bonds in `W'`, with the first line of `eq:comparison` on the sequence `D'` for the rows
`B_+(b)`, at the rate `δ₂` of `Q` (`IsComplexComparisonMove`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_restrictionFamily (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) {B₆ : ℝ} (hB₆ : 0 ≤ B₆) :
    ∃ ϱ c Kh : ℝ, 0 < c ∧ 0 ≤ Kh ∧ ∀ ⦃S : Scales⦄, 2 ≤ S.mT →
      ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄, K.Fits D →
      ∀ ⦃e' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ ⦃R' : ℕ⦄ [NeZero R'] ⦃D' : DomainSeq S e' he' R'⦄, K.Fits D' →
      ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ ⦃heM₁ heM₁' : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂)
        (W' : D'.Support K.eM₁ heM₁' K.R₂), W'.sites ⊆ W.sites →
      ∀ ⦃a s : ℝ⦄, 0 ≤ a → a ≤ c → 0 ≤ s → s ≤ c → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      Z.bound = B₆ → s ≤ Z.radius →
      ∃ (H : (LBond D.toSeqDom → Mat) → Form1 N S.size)
        (w : (LBond D.toSeqDom → Mat) → Site S.size → GLN),
        AnalyticOnNhd ℂ H (rowPolydiscC G (LBond D.toSeqDom) s) ∧
        (∀ x, AnalyticOnNhd ℂ (fun b ↦ (w b x : Mat)) (rowPolydiscC G (LBond D.toSeqDom) s)) ∧
        ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
          D.IsComplexAxialMinimiserDefined hG W.sites K.a₀v Z.data Z.field Z.radius Z.bound
            (retainedBackgroundMovedData (Z.data.toLayer D) b) ∧
          D'.averageRows W'.sites (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius
            Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) Z.field.toConfig ∈
              rowPolydiscC G (LBond D'.toSeqDom) (Kh * ‖b‖) ∧
          (∀ j (hj : j ≤ S.k) (b' : Fin 4 × Site (S.cellNum j)) (hbD : b' ∈ D.layerBonds j hj),
            b' ∈ D'.layerBonds j hj → b' ∈ S.bondsWithin j hj W'.sites →
              bondRows (S.complexAverages (D.complexAxialMinimiser hG W.sites Z.data Z.field
                Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) j)
                  (S.complexAverages Z.field.toConfig j) b' = b (D.toLBond hj b' hbD)) ∧
          IsComplexComparisonMove D' W'.sites ((SupportField.restrict W.sites Z.field).extend 1)
            Q.δ₂ (2 * Q.B₆) Q.Ctm
            (D'.averageRows W'.sites (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius
              Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) Z.field.toConfig)
            (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
              (retainedBackgroundMovedData (Z.data.toLayer D) b)) (H b) (w b) := by
  obtain ⟨ϱ, c, Kh, hc, hKh, h⟩ := hK.exists_restrictionFamily_gauge hQ hB₆
  refine ⟨ϱ, c, Kh, hc, hKh, ?_⟩
  intro S hmT e he R _ D hD e' he' R' _ D' hD' hϱ hΩ heM₁ heM₁' W W' hW a s ha hac hs hsc Z hZ
    hZa hbd hrad
  obtain ⟨H, w, hH, hw, -, hm⟩ := h hmT hD hD' hϱ hΩ W W' hW ha hac hs hsc hZ hZa hbd hrad
  exact ⟨H, w, hH, hw, hm⟩

end WilsonLoop

end CoreLean
