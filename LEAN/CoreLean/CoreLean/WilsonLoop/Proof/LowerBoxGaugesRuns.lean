module

public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Proof.LowerBoxGaugesDomains
public import CoreLean.WilsonLoop.Proof.RegularCellBackground

/-!
# The domains of the lower readings at the backgrounds of the terms of a run

Core `prop:lower-scale-chain`: at the backgrounds of the terms of a run, for small `γ`, the inputs
`HasLowerRegularGauges` hold on every set `X ⊆ Ω_j` of the label, so that the pairs of the
constructions whose real part is the background, or its transform by a gauge transformation with
values in `G`, lie in the spaces on which the regular terms of the scale `j` are defined.

## Main statements

* `exists_eventually_hasLowerRegularGauges_background`: the gauges of the boxes and the derived
  charts at the backgrounds.
* `exists_eventually_mem_lowerRegular_background`: the regular part of a cell, at a pair of the
  constructions over a background.

## Implementation notes

The radius `α₀` of the spaces of the regular terms is a number which does not depend on `γ` (Core
`def:regular-terms`, `ᾱ₀`), while the constant of the backgrounds tends to zero with `γ`; so `γ` is
chosen after `α₀`, uniformly in the torus, the history, the term, the scale and the set.

## References

Core `prop:lower-scale-chain`, `lem:sets-in-spaces`, `lem:gauge-margin`, `sec:regular-values`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Finset RetainedSmallField

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- **The margin of a set of `Ω_j` lies in `W⁺`** for `j ≥ 1`: the sites within the distance
`M a_{j-1}` of a subset of `Ω_j ⊆ Ω₁` lie in `Ω₁` or in the cubes of `π₁` which touch it. -/
theorem Label.siteNbhd_subset_supportPlus {C : CubeSystem} {n j : ℕ} (ℓ : Label C n)
    (hj : 1 ≤ j) (hjn : j ≤ n) {X : Finset (Site C.size)} (hX : X ⊆ ℓ.Ω j) :
    siteNbhd X (C.M * C.L ^ (j - 1)) ⊆ ℓ.supportPlus := fun x hx ↦ by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have hn : 1 ≤ n := hj.trans hjn
  rcases Nat.lt_or_ge j 2 with h | h
  · obtain rfl : j = 1 := by omega
    refine ℓ.mem_supportPlus_of_mem_support_of_dinf_le (ℓ.Ω_one_subset_support hn (hX hy))
      (hxy.trans (Nat.mul_le_mul_left _ ?_))
    simpa using Nat.succ_le_of_lt C.L_pos
  · have hx' : x ∈ ℓ.Ω (j - 1) := by
      refine (ℓ.sep (j - 1) (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _)
        (show y ∈ ℓ.Ω (j - 1 + 1) by rw [Nat.sub_add_cancel (by omega)]; exact hX hy)
        (hxy.trans ?_)
      rw [mul_assoc]
      omega
    exact (ℓ.Ω_one_subset_support hn).trans ℓ.support_subset_supportPlus
      (ℓ.toDomainSeq.Ω_anti (by omega : 1 ≤ j - 1) hx')

/-- **The inputs of `lem:sets-in-spaces` at the backgrounds of the terms** (Core
`prop:lower-scale-chain`, `lem:sets-in-spaces`): for every radius `0 < α₀ ≤ a` of the spaces,
uniformly for small `γ`, on every set `X ⊆ Ω_j` of the label of a term, `j ≤ n`, the gauges of the
boxes and the derived charts exist at every pair whose configuration is `e^{ia₀A'}U^u`, where `U` is
the background of the term, `u` a gauge transformation with values in `G`, and `a_j‖A'‖ ≤ c α₀`.
For `j = 0` the margin of `X` has to lie in the set `W⁺` of the background. -/
theorem exists_eventually_hasLowerRegularGauges_background (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) [NeZero L]
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ForallWLConstantsBeyond G L fun P T C eMc O Hc _ ↦
      ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ a →
        ∀ R : P.WLConstruction T → Prop, P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦
          ∀ S : w.PC.TubeSetting, ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (n : ℕ)
            (hn : n ≤ S.k), 1 ≤ n → ∀ p : CoreTerm S.cubeSystem G n,
            p ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term →
            ∀ y ∈ p.history, p.testFunction (w.runFamily.runData S).c y ≠ 0 →
            ∀ Pp : PairSpaceParams N S.cubeSystem G, Pp.setting.consts.SameNumbers P₀ →
            ∀ j ≤ n, ∀ X ⊆ p.label.Ω j,
              (j = 0 → siteNbhd X S.cubeSystem.M ⊆ p.label.supportPlus) →
            ∀ (u : Site S.cubeSystem.size → G.carrier) (q : PairOn N X)
              (A' : Form1 N S.cubeSystem.size),
              (∀ b : bondsIn X, q.U b =
                expU ((Complex.I * S.cubeSystem.spacing 0) • A' b.1.1 b.1.2) *
                  (((p.background y).gauge u).extend 1 b.1.1 b.1.2).val) →
              (∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) →
              (∀ b ∈ bondsIn X, S.cubeSystem.spacing j * ‖A' b.1 b.2‖ ≤ c * α₀) →
                HasLowerRegularGauges Pp j q
                  (SupportField.restrict X (((p.background y).gauge u).extend 1)) α₀ := by
  -- the block size of the setting is beyond that of the gauges of the boxes
  by_cases hL : 9 ≤ L
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun _ ↦ default,
      .of_forall fun P ↦ absurd (P.fortyNine_le_L.trans' (by norm_num)) hL⟩
  obtain ⟨m₀, a, c, ha, hc, H⟩ := exists_hasLowerRegularGauges_of_mem_regularFields (G := G)
    G.lieInput_of_compactSpace hL hP₀
  refine ⟨a, c, ha, hc, fun _ ↦ default,
    (ZeroCouplingSetting.eventually_le_blockExp fun _ ↦ m₀).mono ?_⟩
  intro P hm₀ T C _ eMc O Hc K _ _ α₀ hα₀ hα₀a R
  obtain ⟨α, hα, hbox⟩ := H hm₀ hα₀ hα₀a
  refine (P.eventually_background_mem_regularFields T C eMc O Hc R hα).mono ?_
  intro w _ hreg S β x n hn hn₁ p hmem y hy hχ Pp hPp j hj X hX hX₀ u q A' hq hA hAs
  refine hbox (C := S.cubeSystem) rfl w.isWLConstruction.e_eq.symm Pp hPp
    (D := p.label.toDomainSeq) le_rfl (by norm_num) (hj.trans hn) hX ?_
    (gauge_mem_regularFields (hreg S β x n hn hn₁ p hmem y hy hχ) u) hq hA hAs
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · simpa using hX₀ rfl
  · exact p.label.siteNbhd_subset_supportPlus hj₀ hj hX

/-- **The regular part of a cell at the backgrounds** (Core `prop:lower-scale-chain`, "The cell
terms"; `lem:sets-in-spaces`): for every radius `0 < α₀ ≤ a` of the spaces of the regular terms,
uniformly for small `γ`, a pair of the constructions whose real part agrees on the regular part
`Q_*(□) ∩ Λ_j` of a cell with the background of a term, or with its transform by a gauge
transformation with values in `G`, lies there in the space of `def:pair-space`, if the radii of the
constructions are small against `α₀`.  No condition on gauges remains
(`IsConstructionPair.mem_lowerRegular`). -/
theorem exists_eventually_mem_lowerRegular_background (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) [NeZero L]
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ForallWLConstantsBeyond G L fun P T C eMc O Hc _ ↦
      ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ a →
        ∀ R : P.WLConstruction T → Prop, P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦
          ∀ S : w.PC.TubeSetting, ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (n : ℕ)
            (hn : n ≤ S.k) (p : CoreTerm S.cubeSystem G n),
            p ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term →
            ∀ y ∈ p.history, p.testFunction (w.runFamily.runData S).c y ≠ 0 →
            ∀ Pp : PairSpaceParams N S.cubeSystem G, Pp.setting.consts.SameNumbers P₀ →
            ∀ {j : ℕ} (hj : j ≤ S.k) (b : (S.cubeSystem.pi j hj).Idx), 1 ≤ j → j ≤ n →
            ∀ {Pe : Type} (T : TermAction N S.cubeSystem Pe)
              {A : TermArgument N S.cubeSystem.size Pe}
              {D : ℕ → Set (Finset (Site S.cubeSystem.size))} {r : EvaluationRadii}
              {𝓚 : ConstructionClasses S.cubeSystem G} {o : ℕ∞} {κ : ConstructionKind}
              {Y : Finset (Site S.cubeSystem.size)} {U : SupportField G Y}
              {F : Form1 N S.cubeSystem.size} {α₁ : ℝ},
              IsConstructionPair Pp D r 𝓚 o κ p.label.Ω j Y (A.pairOn Y) U F →
              p.label.lowerCellCube hj b ⊆ Y → r.ρ₀ j ≤ α₀ → r.ρ₁ j ≤ α₁ → r.ρ₁ j ≤ c * α₀ →
              ∀ u : Site S.cubeSystem.size → G.carrier,
              (∀ e ∈ bondsIn (p.label.lowerCellCube hj b ∩ p.label.Λ j),
                U.extend 1 e.1 e.2 = ((p.background y).gauge u).extend 1 e.1 e.2) →
                A.pairOn _ ∈ pairSpace Pp j (T.termSites p.label (.cell j hj b) ∩ p.label.Λ j)
                  α₀ α₁ α₀ := by
  obtain ⟨a, c, ha, hc, H⟩ := exists_eventually_hasLowerRegularGauges_background G L hP₀
  refine ⟨a, c, ha, hc, H.mono ?_⟩
  intro P T C eMc O Hc K _ H α₀ hα₀ hα₀a R
  refine (H α₀ hα₀ hα₀a R).mono ?_
  intro w _ hw S β x n hn p hmem y hy hχ Pp hPp j hj b hj₁ hjn Pe T A D r 𝓚 o κ Y U F α₁ h hY h₀
    h₁ h₁' u hU
  have hres : SupportField.restrict (p.label.lowerCellCube hj b ∩ p.label.Λ j) (U.extend 1) =
      SupportField.restrict _ (((p.background y).gauge u).extend 1) := funext fun e ↦ hU e.1 e.2
  have hX : p.label.lowerCellCube hj b ∩ p.label.Λ j ⊆ p.label.Ω j :=
    inter_subset_right.trans (p.label.Λ_subset_Ω j)
  refine h.mem_pairSpace_of_forall_hasLowerRegularGauges (inter_subset_left.trans hY) hX h₀ h₁
    fun q A' hq hA hAs ↦ ?_
  change HasLowerRegularGauges Pp j q
    (SupportField.restrict (p.label.lowerCellCube hj b ∩ p.label.Λ j) (U.extend 1)) α₀
  rw [hres]
  exact hw S β x n hn (hj₁.trans hjn) p hmem y hy hχ Pp hPp j hjn _ hX (by omega) u q A'
    (fun e ↦ by rw [hq e, hU e.1 e.2]) hA fun e he ↦ (hAs e he).trans h₁'

end CoreLean.WilsonLoop

end
