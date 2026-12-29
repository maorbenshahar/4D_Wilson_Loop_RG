module

public import CoreLean.WilsonLoop.Proof.LowerScaleActualDomains
public import CoreLean.WilsonLoop.Proof.RegularCellBackground
public import CoreLean.WilsonLoop.Proof.RegularNearSum

/-!
# The bases of the lower readings over regular fields

Core `prop:lower-scale-chain`, "The smoothness of the pairs", case (a): over a gauge field of
`𝔘_W(α)` with a small `α` the pairs read on the cube `Q_*(□)` of a cell of the layer `i ≥ j + 2`
have the data of `lem:base-smooth`. The gauge of the cell is that of
`exists_hasCurrentGauge_of_mem_regularFields`, so that it is no longer an input.

## Main statements

* `exists_baseRead_of_mem_regularFields`: the pair `(U, J(U))` of a regular field, for every bound
  `t` of the smoothness constant.
* `exists_baseRead_of_move_regularField`: a base `e^{ia₀B}U` over a regular field, with the forms of
  its second entry.
* `IsConstructionPair.eqOnInterior_ofCurrent`: a root of `def:evaluation-pairs` whose configuration
  is `U` on a set reads the pair `(U, J(U))` there.
* `exists_eventually_baseRead_background`: the backgrounds of the terms of a run, for small `γ`.

## Implementation notes

The order of the constants is that of the Core: the bound `t`, then the number `s` of
`lem:base-smooth`, then `α`, then `γ`. The class `𝔘_W(α)` is invariant under gauge transformations
with values in `G`, so that the first statement contains the simultaneous transforms of a pair.

## References

Core `prop:lower-scale-chain`, `lem:base-smooth`, `sec:regular-values` ("The gauge of the cell"),
`def:evaluation-pairs`(i), `lem:base-current`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Regular

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The number `s` of `lem:base-smooth` for a bound `t`** (Core `prop:lower-scale-chain`,
"`M t_* ≤ c_D` for `γ` small"): three constants of at most `s` give a constant of at most `t`. -/
theorem exists_base_smooth_le (hG : G.LieInput) {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Set.Ioc (0 : ℝ) (1 / 32), (base_smooth hG).choose * (s + s + s) ≤ t := by
  set K : ℝ := (base_smooth hG).choose
  have hpos : 0 < 3 * |K| + 1 := by positivity
  have hs : 0 < min (1 / 32) (t / (3 * |K| + 1)) := by positivity
  refine ⟨_, ⟨hs, min_le_left _ _⟩, ?_⟩
  have h₁ := (le_div_iff₀ hpos).1 (min_le_right (1 / 32) (t / (3 * |K| + 1)))
  nlinarith [le_abs_self K]

/-- The numbers `s` of `lem:base-smooth` and `α` of the regular fields for a bound `t` of the
smoothness constant, in the order of Core `prop:lower-scale-chain`. -/
private theorem exists_hasCurrentGauge_small (hG : G.LieInput) {L : ℕ} (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ {eM : ℕ}, m₀ ≤ eM →
      ∃ s ∈ Set.Ioc (0 : ℝ) (1 / 32), (base_smooth hG).choose * (s + s + s) ≤ t ∧
      ∃ α : ℝ, 0 < α ∧ ∀ {C : CubeSystem}, C.L = L → C.eM = eM →
      ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx},
        j + 2 ≤ ℓ.cellLayer hj b → ∀ {W : Finset (Site C.size)}, ℓ.Ω 1 ⊆ W →
      ∀ {U : SupportField G W}, U ∈ regularFields ℓ.toDomainSeq W hG α →
      ∀ β' ∈ Set.Ioc 0 βd, ℓ.HasCurrentGauge hj b hG (U.extend 1).toConfig s β' := by
  obtain ⟨m₀, H⟩ := exists_hasCurrentGauge_of_mem_regularFields (G := G) hG hL
  refine ⟨m₀, fun {βd} hβd {t} ht {eM} heM ↦ ?_⟩
  obtain ⟨s, hs, hst⟩ := exists_base_smooth_le hG ht
  obtain ⟨α, hα, h⟩ := H hβd hs.1 heM
  exact ⟨s, hs, hst, α, hα, fun hCL hCe _ ℓ _ _ _ hi _ hW _ hU β' hβ ↦
    h hCL hCe ℓ hi hW hU 1 β' hβ⟩

/-- **The pair of a regular field on the cube of a cell** (Core `prop:lower-scale-chain`, case (a)):
for a block size which is not too small and every `t > 0` there is an `α > 0` such that an argument
which reads `(U, J(U))` on `Q_*(□)`, `U ∈ 𝔘_W(α)`, has the data of `lem:base-smooth` with the bound
`t`, in the unit of the layer `i ≥ j + 2` of the cell, for all exponents `β' ≤ β_d`. -/
theorem exists_baseRead_of_mem_regularFields (hG : G.LieInput) {L : ℕ} (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ {eM : ℕ}, m₀ ≤ eM → ∃ α : ℝ, 0 < α ∧
      ∀ {C : CubeSystem}, C.L = L → C.eM = eM → 32 * C.M * C.L ^ C.k ≤ C.size →
      ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx},
        j + 2 ≤ ℓ.cellLayer hj b → ∀ {W : Finset (Site C.size)}, ℓ.Ω 1 ⊆ W →
      ∀ {U : SupportField G W}, U ∈ regularFields ℓ.toDomainSeq W hG α →
      ∀ {Pe : Type*} {A : TermArgument N C.size Pe},
        (A.pairOn (ℓ.lowerCellCube hj b)).EqOnInterior
          (PairOn.ofCurrent (C.spacing 0) hG (ℓ.lowerCellCube hj b) (U.extend 1).toConfig) →
      ∀ β' ∈ Set.Ioc 0 βd, Nonempty (A.BaseRead (C := C) hG (ℓ.lowerCellCube hj b) j
        (ℓ.cellLayer hj b) βd t β') := by
  obtain ⟨m₀, H⟩ := exists_hasCurrentGauge_small (G := G) hG hL
  refine ⟨m₀, fun {βd} hβd {t} ht {eM} heM ↦ ?_⟩
  obtain ⟨s, hs, hst, α, hα, h⟩ := H hβd ht heM
  refine ⟨α, hα, ?_⟩
  intro C hCL hCe hT n ℓ j hj b hi W hW U hU Pe A hA β' hβ
  have hg := h hCL hCe ℓ hi hW hU β' hβ
  have hji : j ≤ ℓ.cellLayer hj b := by omega
  refine TermArgument.baseRead_of_eqOnInterior (fun e _ ↦ (U.extend 1 e.1 e.2).2) hA
    (isGeodesicallyConvexAt_siteBox _ (Label.lowerCellCube_small hi hT) _) hs hst ?_
    (hg.norm_current_le hji hs.1.le)
  rw [C.spacing_div_spacing_eq_inv_pow hji]
  exact hg.isSmoothPair (fun μ x ↦ (U.extend 1 μ x).2) hs.1.le hβ

/-- **A base over a regular field on the cube of a cell** (Core `prop:lower-scale-chain`, cases (a)
and (b)): for every `t > 0` there are `s > 0` and `α > 0` such that a configuration
`e^{ia₀B}U` over a field `U ∈ 𝔘_W(α)`, with the bounds of `lem:base-smooth` for `B` and for the
forms of the second entry with the constant `s`, has the data of that lemma with the bound `t`. -/
theorem exists_baseRead_of_move_regularField (hG : G.LieInput) {L : ℕ} (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ {eM : ℕ}, m₀ ≤ eM →
      ∃ s : ℝ, 0 < s ∧ ∃ α : ℝ, 0 < α ∧
      ∀ {C : CubeSystem}, C.L = L → C.eM = eM → 32 * C.M * C.L ^ C.k ≤ C.size →
      ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx},
        j + 2 ≤ ℓ.cellLayer hj b → ∀ {W : Finset (Site C.size)}, ℓ.Ω 1 ⊆ W →
      ∀ {U : SupportField G W}, U ∈ regularFields ℓ.toDomainSeq W hG α →
      ∀ {Pe : Type*} {A : TermArgument N C.size Pe} {B : Form1 N C.size}
        {F : SecondEntryForms N C.size},
        BaseSmooth.Move hG (ℓ.lowerCellCube hj b) (C.spacing (ℓ.cellLayer hj b)) βd s
          (U.extend 1).toConfig B A.config →
        (F.IsFormOf G (C.spacing 0) (U.extend 1).toConfig (ℓ.lowerCellCube hj b) fun e ↦
          A.entry e.1.1 e.1.2 - current (C.spacing 0) hG A.config e.1.1 e.1.2) →
        F.HasBaseSize (U.extend 1).toConfig (ℓ.lowerCellCube hj b)
          (C.spacing (ℓ.cellLayer hj b)) βd s →
      ∀ β' ∈ Set.Ioc 0 βd, Nonempty (A.BaseRead (C := C) hG (ℓ.lowerCellCube hj b) j
        (ℓ.cellLayer hj b) βd t β') := by
  obtain ⟨m₀, H⟩ := exists_hasCurrentGauge_small (G := G) hG hL
  refine ⟨m₀, fun {βd} hβd {t} ht {eM} heM ↦ ?_⟩
  obtain ⟨s, hs, hst, α, hα, h⟩ := H hβd ht heM
  refine ⟨s, hs.1, α, hα, ?_⟩
  intro C hCL hCe hT n ℓ j hj b hi W hW U hU Pe A B F hB hF hd β' hβ
  have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  refine ⟨{ Y := ℓ.lowerCellCube hj b
            contains := Finset.Subset.refl _
            paths := isGeodesicallyConvexAt_siteBox _ (Label.lowerCellCube_small hi hT) _
            s := s
            τ := s
            d := s
            hs := hs'
            hτ := hs'
            hd := hs'
            small := by linarith [hs.2]
            bound := hst
            U := (U.extend 1).toConfig
            B := B
            F := F
            real_base := fun e _ ↦ (U.extend 1 e.1 e.2).2
            smooth := ?_
            move := hB
            entry := hF
            size := hd }⟩
  rw [C.spacing_div_spacing_eq_inv_pow (by omega)]
  exact (h hCL hCe ℓ hi hW hU β' hβ).isSmoothPair (fun μ x ↦ (U.extend 1 μ x).2) hs.1.le hβ

end Regular

/-- **The pair read at a root** (Core `lem:base-current`(ii), `prop:lower-scale-chain`, case (a)):
if the configuration of a root of `def:evaluation-pairs` agrees with `U` on the bonds of `X`, the
argument reads the pair `(U, J(U))` on `X`, with its second entry at the interior bonds. -/
theorem IsConstructionPair.eqOnInterior_ofCurrent {C : CubeSystem} {P : PairSpaceParams N C G}
    {𝓚 : ConstructionClasses C G} {R : EvaluationRadii} {D : ℕ → Set (Finset (Site C.size))}
    {Ω : ℕ → Finset (Site C.size)} {m : ℕ} {X Y : Finset (Site C.size)} {V : SupportField G Y}
    {o : ℕ∞} {κ : ConstructionKind} {B : Form1 N C.size} {Pe : Type*}
    {A : TermArgument N C.size Pe}
    (h : IsConstructionPair P D R 𝓚 o κ Ω m Y (A.pairOn Y) V B) (hc : 𝓚.HasRootCurrents P)
    (hk : κ.IsRoot) (hXY : X ⊆ Y) {U : Config N C.size}
    (hU : EqOnBondsIn X (A.pairOn X).toConfig U) :
    (A.pairOn X).EqOnInterior (PairOn.ofCurrent (C.spacing 0) P.setting.hG X U) := by
  have he : (A.pairOn X).EqOnInterior ((A.pairOn X).basePair (C.spacing 0) P.setting.hG B) :=
    (h.eqOnInterior_basePair_of_isRoot hc hk).restrict_basePair hXY
  rw [h.moveField_eq_zero hk, PairOn.basePair, PairOn.base_zero] at he
  exact he.trans (hU.eqOnInterior_ofCurrent _ _)

/-- **The backgrounds of the terms at the cells of the lower scales** (Core
`prop:lower-scale-chain`, case (a) at the pairs `(U_n, J(U_n))`; `sec:regular-values`, "The gauge of
the cell"): for every `t > 0`, uniformly for small `γ`, an argument which reads on `Q_*(□)` the
background of a term with its current, or their transform by a gauge transformation with values in
`G`, has the data of `lem:base-smooth` with the bound `t`. -/
theorem exists_eventually_baseRead_background (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc _ ↦
      ∀ βd : ℝ, βd < 1 → ∀ t : ℝ, 0 < t →
        ∀ R : P.WLConstruction T → Prop, P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦
          ∀ S : w.PC.TubeSetting, S.Admits → ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (n : ℕ)
            (hn : n ≤ S.k) (p : CoreTerm S.cubeSystem G n),
            p ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term →
            ∀ y ∈ p.history, p.testFunction (w.runFamily.runData S).c y ≠ 0 →
            ∀ j (hj : j ≤ S.k) (b : (S.cubeSystem.pi j hj).Idx),
              j + 2 ≤ p.label.cellLayer hj b →
            ∀ (u : Site S.cubeSystem.size → G.carrier) {Pe : Type}
              {A : TermArgument N S.cubeSystem.size Pe},
              (A.pairOn (p.label.lowerCellCube hj b)).EqOnInterior
                ((PairOn.ofCurrent (S.cubeSystem.spacing 0) (w.runFamily.runData S).c.hG
                  (p.label.lowerCellCube hj b) (p.backgroundConfig y)).gauge fun z ↦ u z) →
            ∀ β' ∈ Set.Ioc 0 βd, Nonempty (A.BaseRead (C := S.cubeSystem)
              (w.runFamily.runData S).c.hG (p.label.lowerCellCube hj b) j
              (p.label.cellLayer hj b) βd t β') := by
  -- the block size of the setting is beyond that of the gauge of the box
  by_cases hL : 16 ≤ L
  swap
  · exact ⟨fun _ ↦ default, .of_forall fun P ↦ absurd (P.fortyNine_le_L.trans' (by norm_num)) hL⟩
  obtain ⟨m₀, H⟩ := exists_baseRead_of_mem_regularFields (G := G) G.lieInput_of_compactSpace hL
  refine ⟨fun _ ↦ default, (ZeroCouplingSetting.eventually_le_blockExp fun _ ↦ m₀).mono ?_⟩
  intro P hm₀ T C _ eMc O Hc K _ _ βd hβd t ht R
  obtain ⟨α, hα, hread⟩ := H hβd ht hm₀
  refine (P.eventually_background_mem_regularFields T C eMc O Hc R hα).mono ?_
  intro w _ hreg S hS β x n hn p hmem y hy hχ j hj b hi u Pe A hA β' hβ
  have hin : p.label.cellLayer hj b ≤ n := p.label.topLayer_le _
  have hn₁ : 1 ≤ n := by omega
  have hU := gauge_mem_regularFields (hreg S β x n hn hn₁ p hmem y hy hχ) u
  have hW := (p.label.Ω_one_subset_support hn₁).trans p.label.support_subset_supportPlus
  obtain ⟨x₀, q, -, -, -, hq, hΩ⟩ := p.label.exists_ball_subset_box (hj := hj) (b := b)
    (hL.trans_eq rfl) hi
  have hQ : p.label.lowerCellCube hj b ⊆ p.label.supportPlus :=
    (((siteBox_mono _ (Nat.le_add_right _ 2)).trans hq).trans ((subset_siteNbhd _ _).trans
      hΩ)).trans ((p.label.toDomainSeq.Ω_anti (by omega)).trans hW)
  have hT : 32 * S.cubeSystem.M * S.cubeSystem.L ^ S.cubeSystem.k ≤ S.cubeSystem.size := by
    have h : 32 * (S.cubeSystem.M : ℝ) * L ^ S.k ≤ S.cubeSystem.size :=
      (hS.le_half_size le_rfl).trans (half_le_self (Nat.cast_nonneg _))
    exact_mod_cast h
  have hE : EqOnBondsIn (p.label.lowerCellCube hj b)
      ((p.backgroundConfig y).gauge fun z ↦ (u z : (Matrix (Fin N) (Fin N) ℂ)ˣ))
      (((p.background y).gauge u).extend 1).toConfig := by
    refine (EqOnBondsIn.mono ?_ hQ)
    exact ((SupportField.eqOnBondsIn_extend 1 _ (p.background y)).symm.gauge fun _ _ ↦ rfl).trans
      (SupportField.eqOnBondsIn_extend_gauge (p.background y) u).symm
  refine hread (C := S.cubeSystem) rfl w.isWLConstruction.e_eq.symm hT p.label hi hW hU
    (hA.trans ?_) β' hβ
  rw [← PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ fun z ↦ (u z).2]
  exact hE.eqOnInterior_ofCurrent _ _

end CoreLean.WilsonLoop

end
