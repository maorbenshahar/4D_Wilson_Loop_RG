module

public import CoreLean.WilsonLoop.Core.CentredMinimiserSlice
public import CoreLean.WilsonLoop.Core.LayerRowsFamily
public import CoreLean.WilsonLoop.Core.MovedConfigAverages
public import CoreLean.WilsonLoop.Core.ThirdInsideMove

/-!
# The rows of the averages of a minimiser at complex data (`prop:third-inside`)

Let `c(B)` be the minimiser of a sequence `{Ω_i}` at the data `e^{iB}𝖣`, formed about the minimiser
`c^r` of regular data `𝖣` of `G`.  On the layers of a second sequence with smaller domains it has
the averages `e^{iB_+(B)}` times those of `c^r`.  The rows `B_+(B)` are holomorphic in `B`, with
`‖B_+(B)‖ ≤ K_h‖B‖`.  For `B` with values in `𝔤` the configuration `c(B)` is the minimiser of
regular data of `G`, and `B_+(B)` has values in `𝔤`.

## Main definitions

* `DomainSeq.averageRows`: the rows `B_+` of the averages of a configuration against those of
  another one, on the layers of a sequence.

## Main statements

* `DomainSeq.exists_averageRows_complexAxialMinimiser`: `B_+(B)` is defined and holomorphic, has
  values in `𝔤^c`, and `‖B_+(B)‖ ≤ K_h‖B‖`.
* `MinimiserConstants.IsMinimalOrbit.exists_data_of_mem_rowPolydisc`: at rows with values in `𝔤`
  the minimiser at complex data is the minimiser of regular data of `G`.
* `DomainSeq.exists_lieRows_eq_averageRows`: the rows of the averages of configurations with values
  in `G` have values in `𝔤`.

## References

* Core: `prop:third-inside` ("The third configuration on `Y_h`" and "The first identity"),
  `eq:background-bounds`, `prop:relative-average-order`(vi), `lem:gauged-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational SequenceIndex AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The rows of the averages -/

/-- **The rows of the averages** (Core, `prop:third-inside`, "The third configuration on `Y_h`": the
function `B_+` for which the averages of `U` on the layers of a sequence are `e^{iB_+}` times those
of `V`), at the bonds of the layers with both ends in `W`, and `0` at the others. -/
def DomainSeq.averageRows (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (U V : Config N S.size) (c : LBond D.toSeqDom) : Mat :=
  if (c.1.2.2, D.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 W then
    bondRows (S.complexAverages U c.scale) (S.complexAverages V c.scale) (c.1.2.2, D.lbondSite c)
  else 0

/-- The row of the averages at the bond `b` of the layer `j`. -/
theorem DomainSeq.averageRows_toLBond {W : Finset (Site S.size)} {U V : Config N S.size} {j : ℕ}
    (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj)
    (hbW : b ∈ S.bondsWithin j hj W) :
    D.averageRows W U V (D.toLBond hj b hb) =
      bondRows (S.complexAverages U j) (S.complexAverages V j) b := by
  have h : D.lbondSite (D.toLBond hj b hb) = b.2 := D.lbondSite_toLBond hj b hb
  have h' : (((D.toLBond hj b hb).1.2.2, D.lbondSite (D.toLBond hj b hb)) :
      Fin 4 × Site (S.cellNum j)) = b := Prod.ext rfl h
  rw [averageRows, ite_eq_left (by exact h'.symm ▸ hbW)]
  exact congrArg (bondRows (S.complexAverages U j) (S.complexAverages V j)) h'

variable (D) in
/-- **Moved rows are the rows of complex data** which are moves of the data by the same bound on
every layer. -/
theorem Data.exists_complexData_toLayer_eq (V₀ : Data G S) {b : LBond D.toSeqDom → Mat}
    (hb : ∀ c, b c ∈ G.lieC) :
    ∃ V : ComplexData N S, V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) b ∧
      ∀ j (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj) (V₀.toComplex j) ‖b‖ (V j) := by
  classical
  refine ⟨ComplexData.expMul (fun j b' ↦ if h : ∃ hj, b' ∈ D.layerBonds j hj then
    b (D.toLBond h.1 b' h.2) else 0) V₀.toComplex, funext fun c ↦ ?_, fun j hj b' hb' ↦ ?_⟩
  · have h : (∃ hj, (c.1.2.2, D.lbondSite c) ∈ D.layerBonds c.scale hj) :=
      ⟨c.2.1, D.mem_layerBonds_lbondSite c⟩
    change expU (Complex.I • dite _ _ _) * _ = expU (Complex.I • b c) * _
    rw [dite_eq_left h]
    exact congrArg (fun c' ↦ expU (Complex.I • b c') * V₀.toLayer D c)
      (D.layerBondEquiv.right_inv c)
  · refine ⟨b (D.toLBond hj b' hb'), hb _, norm_le_pi_norm b _, ?_⟩
    change expU (Complex.I • dite _ _ _) * _ = _
    rw [dite_eq_left ⟨hj, hb'⟩]

/-- The row of the averages is `0` at a bond of a layer which is not in `W`. -/
theorem DomainSeq.averageRows_toLBond_of_notMem {W : Finset (Site S.size)} {U V : Config N S.size}
    {j : ℕ} (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj)
    (hbW : b ∉ S.bondsWithin j hj W) : D.averageRows W U V (D.toLBond hj b hb) = 0 := by
  have h : (((D.toLBond hj b hb).1.2.2, D.lbondSite (D.toLBond hj b hb)) :
      Fin 4 × Site (S.cellNum j)) = b := Prod.ext rfl (D.lbondSite_toLBond hj b hb)
  rw [averageRows, ite_eq_right (by exact h.symm ▸ hbW)]

/-! ### The averages of the minimiser at complex data -/

variable [NeZero N] [CompactSpace G.carrier]

/-- **The averages of a minimiser at complex data on the layers of a second sequence** (Core,
`prop:third-inside`, "The third configuration on `Y_h`", by `eq:background-bounds`,
`prop:relative-average-order`(vi) and `lem:gauged-bound`): there are `c > 0` and `K_h ≥ 0`,
depending on `G`, `L` and the bound `B₆` of the background field only, with the following property.
Let
`(V₀, U₀)` be a base of the background field of the sequence `D` on `W`, with the radius `ρ`,
`U₀ ∈ 𝔘_W(α)`, `α ≤ c`, and let `D'` be a sequence with smaller domains and `W' ⊆ W` a set with the
blocks of the bonds of its layers.  Then for the rows `b` with values in `𝔤^c` and `‖b‖ ≤ s`, where
`s ≤ ρ` and `s ≤ c`, the minimiser `c(b)` at the data `e^{ib}V₀` is defined, its averages at the
bonds of the layers of `D'` in `W'` are `e^{iB_+(b)}` times those of `U₀`, `B_+(b)` has values in
`𝔤^c` and depends holomorphically on `b`, and `‖B_+(b)‖ ≤ K_h ‖b‖`. -/
theorem DomainSeq.exists_averageRows_complexAxialMinimiser (hG : G.LieInput) (L : ℕ) {B₆ : ℝ}
    (hB₆ : 0 ≤ B₆) :
    ∃ c Kh : ℝ, 0 < c ∧ 0 ≤ Kh ∧ ∀ ⦃S : Scales⦄, S.L = L → 2 ≤ S.mT → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄
      ⦃R : ℕ⦄ [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ ⦃W : Finset (Site S.size)⦄, D.HasCollar W → ∀ ⦃a₀v ρ : ℝ⦄ ⦃V₀ : Data G S⦄
      ⦃U₀ : GField G S.size⦄, D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ →
      ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ c → SupportField.restrict W U₀ ∈ regularFields D W hG α →
      ∀ ⦃e' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ ⦃R' : ℕ⦄ [NeZero R'] (D' : DomainSeq S e' he' R'),
      (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ ⦃W' : Finset (Site S.size)⦄, W' ⊆ W → D'.ContainsLayerBlocks W' →
      ∀ ⦃s : ℝ⦄, s ≤ ρ → s ≤ c → ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
        D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆
          (retainedBackgroundMovedData (V₀.toLayer D) b) ∧
        D'.averageRows W' (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆
          (retainedBackgroundMovedData (V₀.toLayer D) b)) U₀.toConfig ∈
            rowPolydiscC G (LBond D'.toSeqDom) (Kh * ‖b‖) ∧
        AnalyticAt ℂ (fun b ↦ D'.averageRows W' (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆
          (retainedBackgroundMovedData (V₀.toLayer D) b)) U₀.toConfig) b ∧
        ∀ j (hj : j ≤ S.k), ∀ b' ∈ D'.layerBonds j hj, b' ∈ S.bondsWithin j hj W' →
          S.complexAverages (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆
              (retainedBackgroundMovedData (V₀.toLayer D) b)) j b'.1 b'.2 =
            expU (Complex.I • bondRows (S.complexAverages (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆
              (retainedBackgroundMovedData (V₀.toLayer D) b)) j)
                (S.complexAverages U₀.toConfig j) b') *
              S.complexAverages U₀.toConfig j b'.1 b'.2 := by
  obtain ⟨c₁, C, hc₁, hC, hmove⟩ := DomainSeq.exists_isMovedConfig_complexAxialMinimiser hG L
  obtain ⟨c₂, K, hc₂, hK, havg⟩ := DomainSeq.exists_isMoveOn_complexAverage hG L
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hK₀ : 0 < K := one_pos.trans_le hK
  -- the number `K_h`
  set A := K * (B₆ + C * B₆) with hA
  have hA₀ : 0 ≤ A := by positivity
  refine ⟨min (min c₁ c₂) (min (c₁ / (B₆ + 1)) (min (c₂ / (B₆ + C * B₆ + 1)) (1 / (4 * (A + 1))))),
    A, by positivity, hA₀, ?_⟩
  intro S hS hmT e he R _ D hRM W hW a₀v ρ V₀ U₀ hbase α hα hαc hU₀ e' he' R' _ D' hΩ W' hW'W hW'
    s hsρ hsc b hb
  simp only [le_min_iff] at hαc hsc
  obtain ⟨⟨hs₁, -⟩, hs₂, hs₃, hs₄⟩ := hsc
  have hη := norm_nonneg b
  have hηs : ‖b‖ ≤ s := hb.2
  have hη₂ : B₆ * ‖b‖ ≤ c₁ := by
    rw [le_div_iff₀ (by positivity)] at hs₂
    nlinarith
  have hη₃ : B₆ * ‖b‖ + C * (B₆ * ‖b‖) ≤ c₂ := by
    rw [le_div_iff₀ (by positivity)] at hs₃
    nlinarith [mul_le_mul_of_nonneg_left hηs (by positivity : 0 ≤ B₆ + C * B₆)]
  have hη₄ : A * ‖b‖ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hs₄
    nlinarith [mul_le_mul_of_nonneg_left hηs hA₀]
  -- the minimiser is a move of `U₀`
  obtain ⟨V, hV, hVm⟩ := V₀.exists_complexData_toLayer_eq D hb.1
  obtain ⟨hdef, hcfg⟩ := hmove hS hmT D hRM W hW a₀v ρ B₆ V₀ U₀ hbase hB₆ α hα hαc.1.1 hU₀ V ‖b‖ hη
    (hηs.trans hsρ) (hηs.trans hs₁) hη₂ hVm
  rw [hV] at hdef hcfg
  set U := D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (retainedBackgroundMovedData (V₀.toLayer D) b)
    with hU
  -- its averages
  have key (j) (hj : j ≤ S.k) (b') (hb' : b' ∈ D'.layerBonds j hj)
      (hbW : b' ∈ S.bondsWithin j hj W') :
        AnalyticAt ℂ (fun b ↦ bondRows (S.complexAverages (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆
          (retainedBackgroundMovedData (V₀.toLayer D) b)) j) (S.complexAverages U₀.toConfig j) b')
            b ∧
        bondRows (S.complexAverages U j) (S.complexAverages U₀.toConfig j) b' ∈ G.lieC ∧
        ‖bondRows (S.complexAverages U j) (S.complexAverages U₀.toConfig j) b'‖ ≤ A * ‖b‖ ∧
        S.complexAverages U j b'.1 b'.2 = expU (Complex.I • bondRows (S.complexAverages U j)
          (S.complexAverages U₀.toConfig j) b') * S.complexAverages U₀.toConfig j b'.1 b'.2 := by
    have hcells : S.bondCells hj b' ⊆ W :=
      (hW' j hj b' hb' (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2).trans hW'W
    obtain ⟨hd, hm⟩ := havg hS hmT D hRM hα hαc.1.2 hU₀ (by positivity) (by positivity) hη₃ hcfg hj
      (T := {b'}) fun b'' hb'' ↦ by
        obtain rfl := mem_singleton.1 hb''
        exact ⟨Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hb').1.imp (hΩ j ·) (hΩ j ·)),
          hcells⟩
    obtain ⟨Y, hY, hYn, hYe⟩ := hm b' (mem_singleton_self _)
    replace hYn : ‖Y‖ ≤ A * ‖b‖ := hYn.trans_eq (by rw [hA]; ring)
    rw [← Scales.complexAverages_of_le _ hj, ← Scales.complexAverages_of_le _ hj] at hYe
    have hYb := bondRows_eq_of_eq_expU_mul (by linarith [Real.log_two_gt_d9]) hYe
    refine ⟨analyticAt_bondRows ?_ analyticAt_const ?_, hYb ▸ hY, hYb ▸ hYn, hYb ▸ hYe⟩
    · simp only [Scales.complexAverages_of_le _ hj]
      exact (hd b' (mem_singleton_self _)).analyticAt fun b' hb' ↦ hdef.analyticAt hW.Ω_one_subset
        (retained_background_moved_data_analyticAt _ b) (bondsIn_mono hcells hb')
    · rw [← hU, hYe, mul_inv_cancel_right]
      exact (norm_expU_I_smul_sub_one_le_two_mul (by linarith)).trans_lt (by linarith)
  refine ⟨hdef, ⟨fun c ↦ ?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_⟩,
    analyticAt_pi_iff.2 fun c ↦ ?_, fun j hj b' hb' hbW ↦ (key j hj b' hb' hbW).2.2.2⟩
  · rw [averageRows]
    split_ifs with hc
    · exact (key _ c.2.1 _ (D'.mem_layerBonds_lbondSite c) hc).2.1
    · exact lie_subset_lieC G.zero_mem_lie
  · rw [averageRows]
    split_ifs with hc
    · exact (key _ c.2.1 _ (D'.mem_layerBonds_lbondSite c) hc).2.2.1
    · rw [norm_zero]
      positivity
  · simp only [averageRows]
    split_ifs with hc
    · exact (key _ c.2.1 _ (D'.mem_layerBonds_lbondSite c) hc).1
    · exact analyticAt_const

/-! ### Rows with values in `𝔤` -/

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **At rows with values in `𝔤` the minimiser at complex data is the minimiser of data of `G`**
(Core, `prop:third-inside`, "The first identity": the identities hold at real rows and extend by the
identity theorem; `def:chain-pair`), with the regularity of these data and the averages.  Where
`thm:minimiser` holds at the numbers `K`, there are `c > 0` and `C ≥ 1` with `C c ≤ a^v_1` such
that, for a regular centre `Z` on a support `W` of `D`, whose data are regular with a constant
`a ≤ c`, and for `s ≤ c`, `s` at most the radius of `Z`:

* the averages of the field of `Z` in the sense of `G` are its averages in the sense of `𝔤^c`, at
  the bonds which meet `Ω_j` and whose cells lie in `W`;
* for the rows `b` with values in `𝔤` and `‖b‖ ≤ s` at which the minimiser `c(b)` is defined there
  are data `V₁` of `G`, regular with the constant `C max(a, s)`, with the values `e^{ib}𝖣^r` on the
  layers of `D`; `c(b)` is their minimiser in the axial gauge, with the same averages, and `b` are
  the rows of these against those of the field of `Z`, at the bonds of the layers of `D` in `W`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_data_of_mem_rowPolydisc
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ C * c ≤ K.a₁v ∧ ∀ ⦃S : Scales⦄,
      ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄, K.Fits D →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃a s : ℝ⦄,
      0 ≤ a → a ≤ c → s ≤ c → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      s ≤ Z.radius →
      (∀ j (hj : j ≤ S.k), ∀ b' ∈ S.bondsMeeting j hj (D.Ω j), S.bondCells hj b' ⊆ W.sites →
        ((Data.averages hr ((SupportField.restrict W.sites Z.field).extend 1) j b'.1 b'.2 :
          G.carrier) : GLN) = S.complexAverages Z.field.toConfig j b'.1 b'.2) ∧
      ∀ b ∈ rowPolydisc G (LBond D.toSeqDom) s,
        D.IsComplexAxialMinimiserDefined hG W.sites K.a₀v Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (Z.data.toLayer D) b) →
        ∃ V₁ : Data G S, V₁.toLayer D = retainedBackgroundMovedData (Z.data.toLayer D) b ∧
          IsRegularData hr D W.sites V₁ (C * max a s) ∧
          EqOnBondsIn W.sites (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
            (retainedBackgroundMovedData (Z.data.toLayer D) b)) ((axialMinimiser hr D W.sites hG
              (TransportRule.mean S hr hG) K.a₀v K.a₁v V₁).extend 1).toConfig ∧
          (∀ j (hj : j ≤ S.k), ∀ b' ∈ S.bondsMeeting j hj (D.Ω j), S.bondCells hj b' ⊆ W.sites →
            ((Data.averages hr ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v
              K.a₁v V₁).extend 1) j b'.1 b'.2 : G.carrier) : GLN) =
              S.complexAverages (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
                (retainedBackgroundMovedData (Z.data.toLayer D) b)) j b'.1 b'.2) ∧
          ∀ j (hj : j ≤ S.k) (b' : Fin 4 × Site (S.cellNum j)) (hbD : b' ∈ D.layerBonds j hj),
            b' ∈ S.bondsWithin j hj W.sites →
              bondRows (S.complexAverages (D.complexAxialMinimiser hG W.sites Z.data Z.field
                Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) j)
                  (S.complexAverages Z.field.toConfig j) b' = b (D.toLBond hj b' hbD) := by
  have hB₃ := K.B₃_pos
  have ha₁ := K.a₁v_pos
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := exists_isRegularData_expMul hr hG L
  obtain ⟨cv, hcv, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  have hCA₀ : 0 < CA := by linarith
  refine ⟨min cA (min (K.a₁v / CA) (min (cv / (K.B₃ * CA)) (1 / 2))), CA, by positivity,
    by linarith,
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hCA₀.le).trans_eq
      (mul_div_cancel₀ _ hCA₀.ne'), ?_⟩
  intro S e he R _ D hD heM₁ W a s ha hac hsc Z hZ hZa hrad
  obtain rfl : S.L = L := hD.L_eq
  have hM := hK.minimiserHyp hD W
  set m := CA * max a s with hm
  have hmax := max_le hac hsc
  have hmax' := hsc
  simp only [le_min_iff] at hmax hmax'
  have hm₀ : 0 ≤ m := mul_nonneg hCA₀.le (ha.trans (le_max_left a s))
  have hm₁ : m ≤ K.a₁v := by
    have h := hmax.2.1
    rwa [le_div_iff₀ hCA₀, mul_comm] at h
  have hmv : K.B₃ * m ≤ cv := by
    have h := hmax.2.2.1
    rwa [le_div_iff₀ (by positivity), mul_comm, mul_assoc] at h
  have ham : a ≤ m := (le_max_left a s).trans
    (le_mul_of_one_le_left (ha.trans (le_max_left a s)) (by linarith))
  have hfields {V₁ : Data G S} (hV₁ : IsRegularData hr D W.sites V₁ m) :=
    hM.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hm₀ hm₁ hV₁
  have hZav (j) (hj : j ≤ S.k) (b') (hbΩ : b' ∈ S.bondsMeeting j hj (D.Ω j))
      (hbc : S.bondCells hj b' ⊆ W.sites) : ((Data.averages hr ((SupportField.restrict W.sites
        Z.field).extend 1) j b'.1 b'.2 : G.carrier) : GLN) =
          S.complexAverages Z.field.toConfig j b'.1 b'.2 := by
    rw [Data.averages_apply_of_le hr _ hj, Scales.complexAverages_of_le _ hj]
    exact havg rfl D hD.two_mul_L_le hG (by positivity) hmv
      (hZ.restrict_field ▸ hfields (hZa.mono ham)) rfl 1 hj b' hbΩ hbc
  refine ⟨hZav, fun b hb hdef ↦ ?_⟩
  obtain ⟨B, hB, hBn⟩ := DomainSeq.exists_lieRows_eq hG hb.1
  have hreg : IsRegularData hr D W.sites (Data.expMul hG B Z.data) m :=
    hA rfl D hD.two_mul_L_le W (one_le_two.trans K.two_le_eM₁)
      (by have := K.twentyOne_mul_le_R₂; have := S.three_le_L; omega) (ha.trans (le_max_left a s))
      hmax.1 (hZa.mono (le_max_left a s)) B fun j _ b' _ _ _ ↦
        (hBn j b').trans (hb.2.trans (le_max_right a s))
  have hV₁ : (Data.expMul hG B Z.data).toLayer D =
      retainedBackgroundMovedData (Z.data.toLayer D) b := by
    rw [DomainSeq.toLayer_expMul, hB]
  have hUU₁ : EqOnBondsIn W.sites (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius
      Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) ((axialMinimiser hr D W.sites hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.expMul hG B Z.data)).extend 1).toConfig :=
    fun c' hc' ↦ by
      have h := hdef
      rw [← hV₁] at h ⊢
      rw [DomainSeq.complexAxialMinimiser_toLayer hM.toMinimiserUniquenessHyp hM.hasCollar
        hZ.isBase hZ.isRegularData hZ.restrict_field (hreg.mono hm₁)
        (DomainSeq.dataRows_mem_rowPolydisc_of_mem_rowPolydiscC h.norm_mul_inv_sub_one_lt
          h.layerRows_mem) h.norm_mul_inv_sub_one_lt hc']
      exact congrArg Subtype.val (SupportField.extend_of_mem 1 _ hc').symm
  have hav (j) (hj : j ≤ S.k) (b') (hbΩ : b' ∈ S.bondsMeeting j hj (D.Ω j))
      (hbc : S.bondCells hj b' ⊆ W.sites) : ((Data.averages hr ((axialMinimiser hr D W.sites hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.expMul hG B Z.data)).extend 1) j b'.1 b'.2 :
          G.carrier) : GLN) = S.complexAverages (D.complexAxialMinimiser hG W.sites Z.data Z.field
            Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) j b'.1 b'.2 := by
    rw [Data.averages_apply_of_le hr _ hj, Scales.complexAverages_of_le _ hj,
      havg rfl D hD.two_mul_L_le hG (by positivity) hmv (hfields hreg)
        (SupportField.restrict_extend _ _) 1 hj b' hbΩ hbc]
    exact (Scales.complexAverage_congr (hUU₁.mono hbc)).symm
  refine ⟨_, hV₁, hreg, hUU₁, hav, fun j hj b' hbD hbW ↦ ?_⟩
  have hbW' := Scales.mem_bondsWithin.1 hbW
  have hbΩ := Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hbD).1
  have hbc := hM.containsLayerBlocks j hj b' hbD hbW'.1 hbW'.2
  -- the averages of a minimiser at the bonds of the layers of `D` are its data
  have hdatum {V₂ : Data G S} (hV₂ : IsRegularData hr D W.sites V₂ m) :=
    (hM.containsLayerBlocks.eqOnLayers_averages_extend (hM.isMinimal_axialMinimiser
      (TransportRule.mean S hr hG) (hV₂.mono hm₁)).1.2 1).layer j hj b' hbD hbW'.1 hbW'.2
  refine bondRows_eq_of_eq_expU_mul ((norm_le_pi_norm b _).trans_lt
    ((hb.2.trans hmax'.2.2.2).trans_lt (by linarith [Real.log_two_gt_d9]))) ?_
  rw [← hav j hj b' hbΩ hbc, ← hZav j hj b' hbΩ hbc, ← hdatum hreg, hZ.restrict_field,
    ← hdatum (hZa.mono ham)]
  have h := congrFun hV₁ (D.toLBond hj b' hbD)
  rw [retainedBackgroundMovedData, ← ComplexData.toLayer_toComplex,
    ← ComplexData.toLayer_toComplex, ComplexData.toLayer_toLBond,
    ComplexData.toLayer_toLBond] at h
  exact h

omit [NeZero N] in
/-- **The rows of the averages of configurations with values in `G` have values in `𝔤`** (Core,
`prop:third-inside`, "The first identity"): let the averages of `U` and `V` at the bonds of the
layers of `D` in `W` be those of gauge fields `F` and `F₀`, and let the averages of `U` be
`e^{iB_+}` times those of `V` with `‖B_+‖ ≤ ¼`, for the rows `B_+` with values in `𝔤^c`.  Then
`B_+` has values in `𝔤`, and the averages of `F` are `e^{iB_+}` times those of `F₀` as data of
`G`. -/
theorem DomainSeq.exists_lieRows_eq_averageRows (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r)
    {W : Finset (Site S.size)} {U V : Config N S.size} {F F₀ : GField G S.size} {η : ℝ}
    (hη : η ≤ 1 / 4) (hρ : D.averageRows W U V ∈ rowPolydiscC G (LBond D.toSeqDom) η)
    (hU : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj W →
      ((Data.averages hr F j b.1 b.2 : G.carrier) : GLN) = S.complexAverages U j b.1 b.2)
    (hV : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj W →
      ((Data.averages hr F₀ j b.1 b.2 : G.carrier) : GLN) = S.complexAverages V j b.1 b.2)
    (hexp : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj W →
      S.complexAverages U j b.1 b.2 = expU (Complex.I • bondRows (S.complexAverages U j)
        (S.complexAverages V j) b) * S.complexAverages V j b.1 b.2) :
    ∃ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      D.lieRows hG B = D.averageRows W U V ∧ (∀ j b, ‖LieSpace.val (B j b)‖ ≤ η) ∧
      (Data.averages hr F).EqOnLayers D W (Data.expMul hG B (Data.averages hr F₀)) := by
  have hlie (j) (hj : j ≤ S.k) (b) (hb : b ∈ D.layerBonds j hj) (hbW : b ∈ S.bondsWithin j hj W) :
      bondRows (S.complexAverages U j) (S.complexAverages V j) b ∈ G.lie := by
    have hrow := DomainSeq.averageRows_toLBond (U := U) (V := V) hj hb hbW
    have hn := (hrow ▸ (norm_le_pi_norm _ _).trans hρ.2).trans hη
    refine bondRows_mem_lie (hrow ▸ hρ.1 _) ?_ ?_ ?_
    · rw [hexp j hj b hb hbW, mul_inv_cancel_right]
      exact (norm_expU_I_smul_sub_one_le_two_mul (by linarith)).trans_lt (by linarith)
    · rw [← hU j hj b hb hbW]
      exact G.unitary _ (Subtype.property _)
    · rw [← hV j hj b hb hbW]
      exact G.unitary _ (Subtype.property _)
  have hρlie (c) : D.averageRows W U V c ∈ G.lie := by
    simp only [DomainSeq.averageRows]
    split_ifs with hcW
    · exact hlie _ c.2.1 _ (D.mem_layerBonds_lbondSite c) hcW
    · exact G.zero_mem_lie
  obtain ⟨B, hB, hBn⟩ := DomainSeq.exists_lieRows_eq hG hρlie
  refine ⟨B, hB, fun j b ↦ (hBn j b).trans hρ.2, ⟨fun j hj b hb hb₁ hb₂ ↦ ?_⟩⟩
  have hbW := Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩
  have hval : LieSpace.val (B j b) =
      bondRows (S.complexAverages U j) (S.complexAverages V j) b := by
    rw [← DomainSeq.lieRows_toLBond B hj b hb, hB]
    exact DomainSeq.averageRows_toLBond hj hb hbW
  refine Subtype.ext ?_
  rw [hU j hj b hb hbW, hexp j hj b hb hbW, ← hval, ← hV j hj b hb hbW]
  rfl

end WilsonLoop

end CoreLean
