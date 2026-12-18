import CoreLean.WilsonLoop.Core.MovedPairForms
import CoreLean.WilsonLoop.Core.SpaceStabilityBridge
import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The spaces of pairs are stable under the moves — `prop:space-stability`(i)

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads the older terms at the moved
pairs `(e^{ia₀𝐀}𝐔, 𝐉')` of `eq:moved-pair` (`PairOn.move`) over its argument.
`prop:space-stability`(i) says that the moved pair of a pair with the conditions (i)–(iii) of
`def:pair-space` with the constants `(α₀, α₁, γ₀)` and the real part `U`, by a field `𝐀` and a
function `ψ'` with values in `𝔤^c` whose five numbers of `eq:shift-domain` are at most `ρ`, has the
conditions with the same real part, the condition (ii) with `α₁ + 2ρ`, the plaquettes of (iii) with
`α₀ + C₂₂ρ` and the second entry of (iii) with `γ₀ + C₂₂ρ`, when `α₀ + α₁ ≤ c₁₃` and `ρ ≤ c₁₃`.
This file states it for our pairs (`IsPairSpaceRep`), split along the two entries.

## Main definitions

* `CoreLean.WilsonLoop.spaceStabilityC13 N`: `c₁₃ = min{c₆, (1024√N)⁻¹}`, `c₆ = (48√N)⁻¹` (the
  Core has `(512√N)⁻¹`, see the docstring).
* `CoreLean.WilsonLoop.spaceStabilityC22 N`: `C₂₂ = 13 + 3C₈`, `C₈ = 1024N`
  (`lem:current-expansion`).

## Main statements

* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.exists_move`: the first entry, the condition (ii) with
  `α₁ + 2ρ` and the plaquettes with `α₀ + C₂₂ρ`, with the same real part.
* `CoreLean.WilsonLoop.IsPairSpaceRep.hasDivergenceSize_move`: the second entry, of the size
  `γ₀ + C₂₂ρ`, with values in `𝔤^c`.
* `CoreLean.WilsonLoop.IsPairSpaceRep.exists_move`: **`prop:space-stability`(i)**.

## Implementation notes

* **Upstream's proof.**  Upstream has proved `prop:space-stability`(i) on its own pairs
  (`RetainedSmallField.space_stability_i`, on a set of the torus of a `SeqDom`).  Its condition
  (iii) bounds the plaquettes of `𝐔` of both orientations
  (`RetainedSmallField.PairConditions.plaq_bound`); ours, with the Core, bounds the positively
  oriented ones (`IsPairSpaceConfigRep.plaq_pair_le`), and for a complex `𝐔` the other
  orientation, `|𝐔(∂p)⁻¹ - 1| ≤ ‖𝐔(∂p)⁻¹‖ |𝐔(∂p) - 1|`, is bounded with `2α₀` only.  Our
  representatives are upstream's pairs with the constant `2α₀`
  (`IsPairSpaceRep.pairConditions`, `Core/SpaceStabilityBridge.lean`), not with `α₀`.
* **The first entry** is proved in `Core/MovedPairConfig.lean` from upstream's estimates at one
  bond or one plaquette (`lem:product`, `eq:difference-of-differences`, `cor:moved-plaquette`),
  with the sharper constant `10 ≤ C₂₂` of the plaquettes (`IsPairSpaceConfigRep.move`).
* **The second entry** has the forms `(K + D_𝐔𝐀, ψ + ψ', p')` of the proof
  (`SecondEntryForms.move`, `Core/MovedPairForms.lean`), `K + D_𝐔𝐀` a `2`-form as ours are
  (`def:local-divergence-form`; upstream's condition does not ask it, so the second entry is not
  read back from upstream's conclusion).  Their bounds: `a_j²‖D_𝐔𝐀‖ ≤ 4ρ` bond by bond
  (`IsPairSpaceConfigRep.sq_mul_norm_Dfw_toConfig_le`), and upstream's `Kprime_holder` (the
  Hölder bound of `D_𝐔𝐀`, `3ρ`) and `pprime_sup` (`p'`, `γ₀ + (1 + 3·512N)ρ`) on the bridged
  pair with the constant `2α₀`, read back on our lattice.  Upstream's estimates read `α₀` through
  their smallness `√N α₀ ≤ 1/512` only; for `2α₀` it holds since `c₁₃` is taken with
  `(1024√N)⁻¹` in place of the Core's `(512√N)⁻¹`.
* **The group.**  The second entry asks `G ⊂ G^c` (the values of `𝐔` in `G^c`, upstream's
  `pprime_sup`), which holds for the compact connected `G` of the Core's standing assumptions
  (`GaugeGroup.carrier_le_complexified`).
* **The setting.**  The exponent `β_d` and the number `B_r` are those of the fixed data
  `PairSpaceParams`, which carry upstream's `PairSetting`.

## References

* Core `prop:space-stability`(i), `def:pair-space`, `eq:shift-domain`, `eq:moved-pair`,
  `lem:current-expansion`, `def:local-divergence-form`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

/-! ### The numbers -/

variable (N) in
/-- **The number `c₁₃`** of Core `prop:space-stability`, here `min{c₆, (1024√N)⁻¹}` with
`c₆ = (48√N)⁻¹` of `lem:current-expansion`.  The Core takes `(512√N)⁻¹`; the factor `2` more lets
the plaquettes of the complex configuration of a pair of the other orientation, which are bounded
with `2α₀` only (`IsPairSpaceRep.pairConditions`), satisfy the smallness `√N (2α₀) ≤ 1/512` of
upstream's estimates of the second entry. -/
def spaceStabilityC13 : ℝ := min (1 / (48 * Real.sqrt N)) (1 / (1024 * Real.sqrt N))

variable (N) in
/-- **`C₂₂ = 13 + 3C₈`** (Core `prop:space-stability`), with `C₈ = 1024N` of
`lem:current-expansion`. -/
def spaceStabilityC22 : ℝ := 13 + 3 * (1024 * N)

theorem spaceStabilityC13_pos [NeZero N] : 0 < spaceStabilityC13 N := by
  have : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (NeZero.pos N))
  exact lt_min (by positivity) (by positivity)

theorem spaceStabilityC22_pos : 0 < spaceStabilityC22 N := by
  unfold spaceStabilityC22
  positivity

/-- `√N c₁₃ ≤ 1/1024`: the smallness of upstream's estimates of `prop:space-stability`, with
room for the factor `2` of the plaquettes of the other orientation. -/
theorem sqrt_mul_spaceStabilityC13_le [NeZero N] :
    Real.sqrt N * spaceStabilityC13 N ≤ 1 / 1024 := by
  have : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (NeZero.pos N))
  calc Real.sqrt N * spaceStabilityC13 N ≤ Real.sqrt N * (1 / (1024 * Real.sqrt N)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) this.le
    _ = 1 / 1024 := by field_simp

/-- `c₁₃ ≤ 1/1024`, since `√N ≥ 1`. -/
theorem spaceStabilityC13_le [NeZero N] : spaceStabilityC13 N ≤ 1 / 1024 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have h1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  have := mul_le_mul_of_nonneg_right h1 (spaceStabilityC13_pos (N := N)).le
  linarith [sqrt_mul_spaceStabilityC13_le (N := N)]

/-- `C₂₂ ≥ 10`, the constant of `cor:moved-plaquette` in the proof of `prop:space-stability`(i). -/
theorem ten_le_spaceStabilityC22 : 10 ≤ spaceStabilityC22 N := by
  unfold spaceStabilityC22
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-! ### The two entries of the moved pair -/

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G) {j : ℕ}
  {X : Finset (Site C.size)} {α₀ α₁ γ₀ ρ : ℝ} {q : PairOn N X} {U : SupportField G X}
  {A' A : Form1 N C.size} {ψ : Form0 N C.size}

/-- **The first entry of the moved pair** (Core `prop:space-stability`(i)): if the configuration
of a pair satisfies the conditions (i), (ii) and the plaquettes of (iii) of `def:pair-space` with
the constants `α₀, α₁ ≥ 0`, `α₀ + α₁ ≤ c₁₃`, the real part `U` and the form `A'`, then the moved
pair by a field `𝐀` with values in `𝔤^c` and a function `ψ'` whose five numbers of
`eq:shift-domain` are at most `ρ ≤ c₁₃` has, with the same real part `U` and a form `A''`, the
condition (ii) with `α₁ + 2ρ` and the plaquettes with `α₀ + C₂₂ρ`; the condition (i), on `U`
alone, holds with `α₀` (`hq`), hence with `α₀ + C₂₂ρ`.  The form is `A'' = a₀⁻¹Ψ(a₀𝐀, a₀A')`
and the plaquettes are bounded with `α₀ + 10ρ` (`IsPairSpaceConfigRep.move`); the scale `j ≤ k`
and the function `ψ'` play no role. -/
theorem IsPairSpaceConfigRep.exists_move (hq : IsPairSpaceConfigRep C G P.Br j α₀ α₁ q U A')
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hαc : α₀ + α₁ ≤ spaceStabilityC13 N)
    (hρc : ρ ≤ spaceStabilityC13 N) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ) :
    ∃ A'' : Form1 N C.size, IsPairSpaceConfigRep C G P.Br j (α₀ + spaceStabilityC22 N * ρ)
      (α₁ + 2 * ρ) (q.move (C.spacing 0) P.setting.hG A ψ) U A'' := by
  rcases X.eq_empty_or_nonempty with hX | hX
  · exact ⟨0, .of_eq_empty hX _ _ _⟩
  have hρ₀ := hs.nonneg hX
  have hα₁' : 512 * α₁ ≤ 1 := by linarith [spaceStabilityC13_le (N := N)]
  have hsm : Real.sqrt N * α₀ ≤ 1 / 512 :=
    (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)).trans
      (sqrt_mul_spaceStabilityC13_le.trans (by norm_num))
  have hρ : ρ ≤ 1 / 512 := hρc.trans (spaceStabilityC13_le.trans (by norm_num))
  refine ⟨_, (hq.move P.Br_nonneg hα₀ hsm hα₁' hρ₀ hρ P.setting.hG hA
    hs.isFieldOfSize).mono P.Br_nonneg ?_ le_rfl⟩
  nlinarith [ten_le_spaceStabilityC22 (N := N)]

open Lattices RetainedSmallField RetainedVariational in
/-- **The second entry of the moved pair** (Core `prop:space-stability`(i)): if a pair satisfies
the conditions (i)–(iii) of `def:pair-space` with the constants `α₀, α₁ ≥ 0`,
`α₀ + α₁ ≤ c₁₃`, `γ₀` and the real part `U`, then the second entry
`𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)` of the moved pair by a field `𝐀` and a function `ψ'`
with values in `𝔤^c` whose five numbers of `eq:shift-domain` are at most `ρ ≤ c₁₃` has its values
in `𝔤^c` and is of the size `γ₀ + C₂₂ρ` at the scale `j` on `X` with respect to `U`, with the forms
`(K + D_𝐔𝐀, ψ + ψ', p')` of the proof (see the module docstring); `G` is compact and connected,
the Core's standing assumption. -/
theorem IsPairSpaceRep.hasDivergenceSize_move [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hq : IsPairSpaceRep C G P.βd P.Br j α₀ α₁ γ₀ q U A') (hj : j ≤ C.k) (hα₀ : 0 ≤ α₀)
    (hα₁ : 0 ≤ α₁) (hαc : α₀ + α₁ ≤ spaceStabilityC13 N) (hρc : ρ ≤ spaceStabilityC13 N)
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ) :
    (∀ b, (q.move (C.spacing 0) P.setting.hG A ψ).J b ∈ G.lieC) ∧
      HasDivergenceSize G C.toScales (U.extend 1).toConfig X j P.βd
        (γ₀ + spaceStabilityC22 N * ρ) (q.move (C.spacing 0) P.setting.hG A ψ).J := by
  have hComplex : G.carrier ≤ G.complexified := G.carrier_le_complexified
  have hW := hq.toIsPairSpaceConfigRep.toConfig_mem_complexified P.setting.hG hComplex
  refine ⟨PairOn.move_J_mem P.setting.hG hq.J_mem hW hA hψ, ?_⟩
  rcases X.eq_empty_or_nonempty with hX | hX
  · exact .of_eq_empty hX _
  have hρ₀ := hs.nonneg hX
  obtain ⟨F, hF, hFs⟩ := hq.size
  have hj₀ := C.spacing_pos j
  have hγ₀ : 0 ≤ γ₀ := by
    obtain ⟨x, hx⟩ := hX
    exact (by positivity : (0 : ℝ) ≤ C.spacing j ^ 2 * ‖F.ψ x‖).trans (hFs.ψ_le x hx hx)
  -- the smallness of upstream's estimates, with `2α₀` for the plaquettes
  have hsq := sqrt_mul_spaceStabilityC13_le (N := N)
  have hα₁' : 512 * α₁ ≤ 1 := by linarith [spaceStabilityC13_le (N := N)]
  have hsmα : Real.sqrt N * α₀ ≤ 1 / 1024 :=
    (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)).trans hsq
  have hsm₂ : Real.sqrt N * (2 * α₀) ≤ 1 / 512 := by linarith
  have hρs : 512 * Real.sqrt N * ρ ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hρc (Real.sqrt_nonneg (N : ℝ))]
  -- upstream's setting: the torus sequence of `C` and the closed union of the cells of `X`
  set D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)
  have hXD := D.ef_preimage_toTorus X
  set h := D.size_eq_N0
  set a : ℂ := (C.spacing 0 : ℂ)
  set V := (U.extend 1).toConfig
  set Fs := SecondEntryForms.gradForms a V A ψ
  have haC : PairConcrete.aC D.toSeqDom = a := by rw [PairConcrete.aC, D.a0_toSeqDom]
  have hsp : sp D.toSeqDom.L D.toSeqDom.k j = C.spacing j := D.sp_toSeqDom j
  have hUc : supportedConfigValue D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
      (U.toSupportedOfEq hXD) = V.cast h :=
    SupportField.supportedConfigValue_toSupportedOfEq hXD U
  have hpc : pairConfig D.toSeqDom (pairOnEquiv hXD q) = q.toConfig.cast h := by
    rw [pairConfig_eq_cast hXD, Equiv.symm_apply_apply]
  have hc := hq.pairConditions D (Q := P.setting.pair) hα₀ hα₁ hγ₀ (by linarith)
  have hj2 := pow_pos hj₀ 2
  have hj3 := pow_pos hj₀ 3
  -- the five numbers of the shift, and the forms of the second entry, in upstream's form
  have hA₁ : sp D.toSeqDom.L D.toSeqDom.k j * sup1On D.toSeqDom (C.toTorus X)
      (Form1.cast h A) ≤ ρ := by
    rw [hsp, ← le_div_iff₀' hj₀]
    refine sup1On_cast_le hXD A (div_nonneg hρ₀ hj₀.le) fun b hb ↦ ?_
    rw [le_div_iff₀' hj₀]
    exact hs.A_le b hb
  have hA₂ : sp D.toSeqDom.L D.toSeqDom.k j ^ 2 * supGradOn D.toSeqDom (C.toTorus X)
      (supportedConfigValue D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
        (U.toSupportedOfEq hXD)) (Form1.cast h A) ≤ ρ := by
    rw [hUc, hsp, ← le_div_iff₀' hj2]
    refine supGradOn_cast_le hXD V A (div_nonneg hρ₀ hj2.le) fun x μ ν hp ↦ ?_
    rw [haC, le_div_iff₀' hj2]
    exact hs.forms.K_le x (hp (mem_plaqCorners_self x μ ν)) μ ν hp
  have hA₃ : sp D.toSeqDom.L D.toSeqDom.k j ^ 2 * holderGradOn D.toSeqDom (C.toTorus X) j
      (supportedConfigValue D.toSeqDom (fineSet D.toSeqDom (C.toTorus X))
        (U.toSupportedOfEq hXD)) P.βd (Form1.cast h A) ≤ ρ := by
    rw [hUc, hsp, ← le_div_iff₀' hj2]
    refine holderGradOn_cast_le hXD (div_nonneg hρ₀ hj2.le) ?_
    rw [haC]
    exact hs.forms.K_holder
  have hψ₁ : sp D.toSeqDom.L D.toSeqDom.k j ^ 2 *
      sup0On D.toSeqDom (C.toTorus X) (Fs.cast h).ψ ≤ ρ := by
    rw [hsp, ← le_div_iff₀' hj2]
    refine sup0On_cast_le hXD (div_nonneg hρ₀ hj2.le) fun x hx ↦ ?_
    rw [le_div_iff₀' hj2]
    exact hs.forms.ψ_le x hx hx
  have hAl : ∀ μ y, Form1.cast h A μ y ∈ G.lieC := fun μ y ↦ by
    rw [← Site.cast_cast_symm h y, Form1.cast_apply_cast]
    exact hA μ _
  have hp : sp D.toSeqDom.L D.toSeqDom.k j ^ 3 *
      supInteriorOn D.toSeqDom (C.toTorus X) (F.cast h).p ≤ γ₀ := by
    rw [hsp, ← le_div_iff₀' hj3]
    refine supInteriorOn_cast_le hXD (div_nonneg hγ₀ hj3.le) fun b hb ↦ ?_
    rw [le_div_iff₀' hj3]
    exact hFs.p_le b hb (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
  -- upstream's estimates (`Kprime_sup`, `Kprime_holder`, `pprime_sup`)
  have hKs := Kprime_sup _ P.setting.hG hc (Form1.cast h A) hA₁ hA₂ hα₁'
  have hKh := Kprime_holder _ P.setting.hG hj hc (Form1.cast h A) hA₁ hA₂ hA₃
    (by positivity) hsm₂ hα₁'
  have hpp := pprime_sup _ P.setting.hG hComplex hc (F.cast h).p hp
    (Form1.cast h A) hAl (Fs.cast h).ψ hA₁ hA₂ hψ₁ hKs (by positivity) hsm₂ hα₁' hρs
  rw [hpc, hUc, hsp] at hKh
  rw [hpc, hUc, hsp] at hpp
  -- back on our lattice
  have hKh' : HolderBoundOn V X X (C.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ D1 a q.toConfig A i.1 i.2) (3 * ρ / C.spacing j ^ 2) P.βd := by
    refine holderBoundOn_D1_of_holder2On_le (by positivity) (fun μ ν x x' hx ↦
      D.pairBox_subset_toTorus (squareOffsets_nonempty μ ν) hx) ?_
    rw [le_div_iff₀' hj2, ← haC]
    exact hKh
  have hpm (μ : Fin 4) (x : Site C.size) :
      pMoved D.toSeqDom P.setting.hG (q.toConfig.cast h) (V.cast h) (F.cast h).p
        (Form1.cast h A) (Fs.cast h).ψ μ (x.cast h) =
      (F.move a P.setting.hG V q.toConfig A ψ).p μ x := by
    have e : Fcur D.toSeqDom P.setting.hG (q.toConfig.cast h) (Form1.cast h A) =
        currentRemainder (PairConcrete.aC D.toSeqDom) P.setting.hG (q.toConfig.cast h)
          (Form1.cast h A) := rfl
    simp only [pMoved, e, haC]
    rw [SecondEntryForms.cast_p_apply_cast, Ds2_D1_cast_apply_cast, Ds2_D1_cast_apply_cast,
      SecondEntryForms.D0_cast_apply_cast, SecondEntryForms.D0_cast_apply_cast,
      currentRemainder_cast_apply_cast]
    rfl
  have hC₂₂ : 10 ≤ spaceStabilityC22 N := ten_le_spaceStabilityC22
  have hC₄ : 4 * ρ ≤ spaceStabilityC22 N * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ₀
  refine ⟨F.move a P.setting.hG V q.toConfig A ψ,
    hF.move (fun μ x ↦ hComplex ((U.extend 1) μ x).2) hW hA hψ, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `a_j² ‖K + D_𝐔𝐀‖ ≤ γ₀ + 4ρ`
    intro x hx μ ν hp
    have h₁ : C.spacing j ^ 2 * ‖Dfw a q.toConfig μ (A ν) x‖ ≤ 2 * ρ :=
      hq.toIsPairSpaceConfigRep.sq_mul_norm_Dfw_toConfig_le hα₁' hs.isFieldOfSize hp
    have h₂ : C.spacing j ^ 2 * ‖Dfw a q.toConfig ν (A μ) x‖ ≤ 2 * ρ :=
      hq.toIsPairSpaceConfigRep.sq_mul_norm_Dfw_toConfig_le hα₁' hs.isFieldOfSize
        (plaqCorners_comm x μ ν ▸ hp)
    have h₃ : ‖F.K μ ν x + D1 a q.toConfig A μ ν x‖ ≤
        ‖F.K μ ν x‖ + (‖Dfw a q.toConfig μ (A ν) x‖ + ‖Dfw a q.toConfig ν (A μ) x‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    have h₄ := mul_le_mul_of_nonneg_left h₃ hj2.le
    rw [mul_add, mul_add] at h₄
    simp only [SecondEntryForms.move_K, Pi.add_apply]
    linarith [hFs.K_le x hx μ ν hp]
  · -- the Hölder bound of `K + D_𝐔𝐀`
    refine (hFs.K_holder.add hKh').mono_const ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hj2.le
  · intro x hx _
    have h₂ : C.spacing j ^ 2 * ‖ψ x‖ ≤ ρ := hs.forms.ψ_le x hx hx
    have h₃ := mul_le_mul_of_nonneg_left (norm_add_le (F.ψ x) (ψ x)) hj2.le
    rw [mul_add] at h₃
    simp only [SecondEntryForms.move_ψ, Pi.add_apply]
    linarith [hFs.ψ_le x hx hx]
  · refine (hFs.ψ_holder.add hs.forms.ψ_holder).mono_const ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hj2.le
  · -- `a_j³ ‖p'‖ ≤ γ₀ + (1 + 3·512N)ρ`
    intro b hb _
    have := norm_le_of_supInteriorOn_le hXD ((le_div_iff₀' hj3).2 hpp) hb
    rw [hpm, le_div_iff₀' hj3] at this
    have hC : (1 + 3 * (512 * N)) * ρ ≤ spaceStabilityC22 N * ρ :=
      mul_le_mul_of_nonneg_right (by unfold spaceStabilityC22; linarith) hρ₀
    linarith

/-- **`prop:space-stability`(i): the spaces of pairs are stable under the moves.**  If a pair
satisfies the conditions (i)–(iii) of `def:pair-space` with the constants `α₀, α₁ ≥ 0`,
`α₀ + α₁ ≤ c₁₃`, `γ₀`, the real part `U` and the form `A'`, then its moved pair (`eq:moved-pair`)
by a field `𝐀` and a function `ψ'` with values in `𝔤^c` whose five numbers of `eq:shift-domain`
are at most `ρ ≤ c₁₃` satisfies them with the same real part `U`, the constants
`(α₀ + C₂₂ρ, α₁ + 2ρ, γ₀ + C₂₂ρ)`, and a form `A''`.  The condition (i), which reads `U` alone,
holds with `α₀` itself (`hq`); the Core states the plaquettes of (iii) with `α₀ + C₂₂ρ`, which is
the first constant here.  `G` is compact and connected, the Core's standing assumption. -/
theorem IsPairSpaceRep.exists_move [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hq : IsPairSpaceRep C G P.βd P.Br j α₀ α₁ γ₀ q U A')
    (hj : j ≤ C.k) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hαc : α₀ + α₁ ≤ spaceStabilityC13 N)
    (hρc : ρ ≤ spaceStabilityC13 N) (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales (U.extend 1).toConfig X j P.βd ρ A ψ) :
    ∃ A'' : Form1 N C.size, IsPairSpaceRep C G P.βd P.Br j (α₀ + spaceStabilityC22 N * ρ)
      (α₁ + 2 * ρ) (γ₀ + spaceStabilityC22 N * ρ) (q.move (C.spacing 0) P.setting.hG A ψ) U A'' :=
  let ⟨A'', h⟩ := hq.toIsPairSpaceConfigRep.exists_move P hα₀ hα₁ hαc hρc hA hs
  let ⟨hJ, hsize⟩ := hq.hasDivergenceSize_move P hj hα₀ hα₁ hαc hρc hA hψ hs
  ⟨A'', { h with J_mem := hJ, size := hsize }⟩

end WilsonLoop

end CoreLean
