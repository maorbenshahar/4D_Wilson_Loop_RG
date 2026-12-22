import CoreLean.WilsonLoop.Core.LocalisedBackgroundStep
import CoreLean.WilsonLoop.Core.MinimiserLocality
import CoreLean.WilsonLoop.Core.NewDataConstant
import CoreLean.WilsonLoop.Core.OldTestsParts
import CoreLean.WilsonLoop.Core.SmallerSupportExistence

/-!
# `lem:old-tests`(iii): the reference fields of the cubes in the new region

Core `lem:old-tests`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds, for a cube `□'` of
`𝗌_{n+1}` with `□'^{∼4} ⊂ Ω_{n+1}`, the deviation of the field `V^{(n)} = M^n(U_{n+1})` of the new
sequence of a step from the reference field `V^{(n)}_{□'} = M^n(U_{n+1,□'}(V_{n+1}))` of the cube
on the bonds of `(□'^{∼2})^*`:
`‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`.  The Core's proof is
`lem:localised-background`(iii) "with `Y = W' = □'^{∼4}` and the minimal sequence of `W'` of the
order `n + 1`".  This file carries that proof out, from the lemma
(`MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le`,
`Core/SmallerSupport.lean`), and gives part (iii) of `lem:old-tests`
(`OldTestsConstants.ReferenceFieldHolds`, `Core/OldTestsParts.lean`) at all small numbers.

## Main statements

* `DomainSeq.localisedSeq_eq_minimalSeq`: the sequence localised to a set in `Ω_p` is the minimal
  sequence of the set.
* `mixedData_eqOnBondsUpTo_averages`, `axialMinimiser_mixedData_eq_of_subset`: on a set in `Ω` the
  data of the localised minimiser are the averages of the straight extension of `V_{n+1}`, and so
  is its minimiser that of these data ("so that `U_{W'} = U'`").
* `MinimiserConstants.isLocalisedBackgroundSetting_minimalSeq`: a sequence of the order `n + 1`
  and the minimal sequence of a set `X ⊆ Ω_{n+1}`, with a support in `X`, form a setting of
  `lem:localised-background`.
* `isDeep_cubeSeq_of_mem_deviationBonds`: the ends of the bonds of `(□'^{∼2})^*` are points of
  `lem:localised-background`(ii) for the minimal sequence of `□'^{∼4}`, with
  `d'(y, S) ≥ M₂ R_{n+1}`.
* `MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le`: the bound of
  `lem:localised-background`(iii) between the background of a sequence of the order `n + 1` and
  the minimiser of a cube `□'` with `□'^{∼4} ⊆ Ω_{n+1}`, at the numbers of `thm:minimiser`.
* `MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_cubeReferenceField_le`: the
  same at a step, for the tests of a history.
* `MinimiserConstants.IsLocalisedBackgroundConstants.referenceFieldHolds`: part (iii) of
  `lem:old-tests` at numbers `O` with `10 B₃ L² c₈ ≤ a^v_1`, `3 L² c₈ ≤ a_∘`,
  `δ₂(O) ≤ 2 δ₂` and `C₁₂ ≥ 10 K₃ C_c C_s B₃ L²`.
* `MinimiserConstants.IsMinimalOrbit.exists_referenceFieldHolds`: part (iii) holds at all numbers
  below some numbers, for every block size `M_c` beyond a bound.

## Implementation notes

* **The distance.**  The Core takes the ends of the bonds of `(□'^{∼2})^*` at the weighted distance
  `2 M₂ R_{n+1} - 20 M_c - 3 ≥ M₂ R_{n+1}` from the set `S` of the lemma.  Here `□'^{∼2}` is at the
  `ℓ^∞`-distance `2 M₂ R_{n+1} a_{n+1}` from the complement of `□'^{∼4}`
  (`CubeGrid.distGE_unionSites_enlargeIter`), the ends of the bonds within `a_n` of `□'^{∼2}`, and
  `(M₂ R_{n+1} + 20 M_c + 2) a_{n+1} + a_n ≤ 2 M₂ R_{n+1} a_{n+1}` by `M_c ≤ M₂` and
  `R_{n+1} ≥ 50`.
* **The numbers.**  `ε' = 2 L² (1 + κ_s) ε̂ ≤ (5/2) L² ε̂` by `κ_s ≤ ¼`, so that the bound
  `4 K₃ C_c C_s B₃ ε' e^{-½ δ₂ M₂ R_{n+1}}` of `eq:localised-background` is at most
  `C₁₂ e^{-¼ δ₂(O) M₂ R_{n+1}} ε̂` for `C₁₂ ≥ 10 K₃ C_c C_s B₃ L²` (the Core:
  `C₁₂ ≥ 8 K₃ C_c C_s B₃ L² (1 + κ_s)`) and `δ₂(O) ≤ 2 δ₂`.
* **The tests of `def:step-regions`(i)** are a hypothesis of the part as the Core states it, and
  are not used: the regularity of the data of `U_{W'}` comes from `lem:localised-background`
  (`IsLocalisedBackgroundConstants.mixedDataRegular`).

## References

* Core, `lem:old-tests` and its proof of (iii), `lem:localised-background`,
  `def:minimal-sequence` and the remark after it, `def:localised-sequence`,
  `def:cube-minimiser`, `def:step-regions`(iii).
-/

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The sequence localised to a set in `Ω_p` -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eMc M₁ : ℕ}
  {X : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {p : ℕ}
  {hp : p ≤ S.k}

/-- **The sequence localised to a set `X ⊆ Ω_p` is the minimal sequence of `X`** (Core,
`def:localised-sequence`, and the proof of `lem:old-tests`(iii): "the minimal sequence of `W'` of
the order `n + 1`, whose domains are contained in `W' ⊂ Ω_{n+1}` and hence in those of the new
sequence"): the domains `Ω_i(X)`, `1 ≤ i ≤ p`, lie in `X ⊆ Ω_p ⊆ Ω_i`. -/
theorem localisedSeq_eq_minimalSeq (hX : X ⊆ D.Ω p) :
    D.localisedSeq eMc M₁ X heMc heMc_le hR p hp = minimalSeq S eMc M₁ X heMc p hp := by
  refine DomainSeq.ext (funext fun i ↦ ?_)
  rw [localisedSeq_Ω, minimalSeq_Ω, inter_eq_right]
  obtain _ | i := i
  · rw [D.Ω_zero]
    exact subset_univ _
  rcases Nat.lt_or_ge p (i + 1) with hi | hi
  · rw [minimalΩ_of_lt hi]
    exact empty_subset _
  · rw [minimalΩ_of_le hi]
    exact (minimalDomain_subset (Nat.succ_pos i)).trans (hX.trans (D.Ω_anti hi))

end DomainSeq

/-! ### The data of the localised minimiser on a set in `Ω` -/

section MixedData

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {hr : G.IsLogRadius r}
  {Ω X : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k} {V' : GField G (S.cellNum (n + 1))}
  {Vn : GField G (S.cellNum n)}

/-- **On a set in `Ω` the data of the localised minimiser are the averages of the straight
extension of `V_{n+1}`** (Core, the proof of `lem:old-tests`(iii): "its data in that lemma
consists of the averages of the straight extension of `V_{n+1}`, every bond of `W'` having its
ends in `Ω_{n+1}`"): the data `mixedData` agree with them, up to every order, on the bonds in a
set `X ⊆ Ω`. -/
theorem mixedData_eqOnBondsUpTo_averages (hX : X ⊆ Ω) (m : ℕ) :
    (mixedData S hr Ω n hn V' Vn).EqOnBondsUpTo m X
      (Data.averages hr (straightExt S (n + 1) hn V')) :=
  Data.eqOnBondsUpTo_iff.2 fun i hi _ b hb ↦ by
    rw [mixedData_of_mem hi (Scales.mem_bondsMeeting.2
      (.inl (hX (CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hb).1)))), Data.averages_apply_of_le]

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hG : G.LieInput}
  {𝔱 : TransportRule G S} {a₀v a₁v : ℝ}

/-- **The localised minimiser on a set in `Ω` is the minimiser for the averages of the straight
extension of `V_{n+1}`** (Core, the proof of `lem:old-tests`(iii): "so that `U_{W'} = U'`"): for
a sequence of the order `n + 1` whose first domain lies in a union `X ⊆ Ω` of cells of
`T^{(n+1)}`, the minimiser on `X` in the axial gauge reads the data on the bonds in `X` only
(`Data.EqOnBondsUpTo.axialMinimiser_eq`), where the data `mixedData` are those averages
(`mixedData_eqOnBondsUpTo_averages`). -/
theorem axialMinimiser_mixedData_eq_of_subset (hX : X ⊆ Ω)
    (hXu : (S.cells (n + 1) hn).IsUnion X) (hΩ1 : D.Ω 1 ⊆ X) (hD : D.Ω (n + 2) = ∅) :
    axialMinimiser hr D X hG 𝔱 a₀v a₁v (mixedData S hr Ω n hn V' Vn) =
      axialMinimiser hr D X hG 𝔱 a₀v a₁v (Data.averages hr (straightExt S (n + 1) hn V')) :=
  (mixedData_eqOnBondsUpTo_averages hX (n + 1)).axialMinimiser_eq hn hXu hΩ1 hD

end MixedData

/-! ### The minimal sequence of a set in `Ω_{n+1}` as a setting of the lemma -/

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

section MinimalSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {heMc : eMc ≤ S.mT} {M₁ : ℕ} {X : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k}
  {heM₁ : K.eM₁ ≤ S.mT + S.k} {W : D.Support K.eM₁ heM₁ K.R₂}
  {Y : (minimalSeq S eMc M₁ X heMc (n + 1) hn).Support K.eM₁ heM₁ K.R₂} {V : Data G S}
  {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)} {ε : ℝ}

/-- **The minimal sequence of a set in `Ω_{n+1}` is a second sequence of
`lem:localised-background`** (Core, the proof of `lem:old-tests`(iii)): a sequence `D` of the
order `n + 1` with a support `W` and data regular on `W`, and the minimal sequence of the order
`n + 1` of a set `X ⊆ Ω_{n+1}` with a support `Y ⊆ X ∩ W`, form a setting of the lemma
(`IsLocalisedBackgroundSetting`), for `M₁ ≤ M_c`.

* The domains of the minimal sequence "are contained in `X ⊂ Ω_{n+1}` and hence in those of the
  new sequence": it is the sequence localised to `X` (`DomainSeq.localisedSeq_eq_minimalSeq`).
* The first property: "its top layer consists of bonds of the layer `n + 1` of the new sequence,
  and the bonds of its lower layers have an end within the distance `20 M_c a_{n+1}` of the
  complement" (`DomainSeq.layerBonds_localisedSeq_sdiff_subset`).
* "The second property of the lemma holds because `X ⊂ Ω_{n+1}`." -/
theorem isLocalisedBackgroundSetting_minimalSeq (hD : K.Fits D)
    (hD' : K.Fits (minimalSeq S eMc M₁ X heMc (n + 1) hn)) (heMc_le : eMc ≤ e) (hR : 27 ≤ R)
    (hΩ : D.Ω (n + 2) = ∅) (hM₁ : M₁ ≤ S.L ^ eMc) (hXΩ : X ⊆ D.Ω (n + 1)) (hYX : Y.sites ⊆ X)
    (hYW : Y.sites ⊆ W.sites) (hV : IsRegularData hr D W.sites V ε) (hε : 0 ≤ ε)
    (h4 : 4 * K.B₃ * ε ≤ K.a₁v) (hV' : D.EqOnLayer W.sites (n + 1) hn (V (n + 1)) V')
    (hVn : D.EqOnLayer W.sites n (Nat.le_of_succ_le hn) (V n) Vn) :
    K.IsLocalisedBackgroundSetting hr eMc D (minimalSeq S eMc M₁ X heMc (n + 1) hn) W Y hn V V'
      Vn ε := by
  have hloc : D.localisedSeq eMc M₁ X heMc heMc_le hR (n + 1) hn =
      minimalSeq S eMc M₁ X heMc (n + 1) hn := DomainSeq.localisedSeq_eq_minimalSeq hXΩ
  exact
    { fits := hD
      fits' := hD'
      eMc_le := heMc_le
      twentySeven_le := hR
      Ω_eq_empty := hΩ
      Y_subset := fun x hx ↦ mem_inter.2 ⟨hYW hx, D.Ω_anti n.le_succ (hXΩ (hYX hx))⟩
      Ω_subset := fun i ↦ hloc ▸ DomainSeq.localisedSeq_Ω_subset i
      layerBonds_sdiff_subset := fun i hi ↦ by
        have h := D.layerBonds_localisedSeq_sdiff_subset eMc M₁ X (heMc := heMc)
          (heMc_le := heMc_le) (hR := hR) (hp := hn) hM₁ hΩ i hi
        rw [hloc] at h
        exact h.trans (Scales.bondsMeeting_mono
          (siteNbhd_mono (compl_subset_compl.2 hYX) le_rfl))
      mem_or_le_dinf := fun x hx _ ↦ .inl (hXΩ (hYX hx))
      isRegularData := hV
      ε_nonneg := hε
      four_mul_B₃_mul_le := h4
      eqOnLayer_succ := hV'
      eqOnLayer := hVn }

end MinimalSeq

end MinimiserConstants

/-! ### The bonds of `(□'^{∼2})^*` deep in `□'^{∼4}` -/

/-- **The ends of the bonds of `(□'^{∼2})^*` are points of `lem:localised-background`(ii) with
`d'(y, S) ≥ M₂ R_{n+1}`** (Core, the proof of `lem:old-tests`(iii): "a bond `b` of `(□'^{∼2})^*`
has its ends within `a_n` of `□'^{∼2}` [...] at a weighted distance of at least
`2 M₂ R_{n+1} - 20 M_c - 3 ≥ M₂ R_{n+1}` from the ends of the bonds of the set `S` of the
lemma"): for a cube `□'` of `𝗌_{n+1}`, `M₁ ≤ M_c ≤ M₂` and `R_{n+1} ≥ 50`, the ends of a bond of
`(□'^{∼2})^*` lie in `□'^{∼4}`, in the domain of the order `n` of its minimal sequence of the
order `n + 1`, and at the weighted distance `M₂ R_{n+1}` from the bonds of its layers within
`20 M_c a_{n+1}` of the complement of `□'^{∼4}` (`DomainSeq.IsDeep`).  The set `□'^{∼2}` is at
the `ℓ^∞`-distance `2 M₂ R_{n+1} a_{n+1}` from the complement of `□'^{∼4}`, two layers of cubes of
`𝗆_{n+1}` (`CubeGrid.distGE_unionSites_enlargeIter`), and
`(M₂ R_{n+1} + 20 M_c + 2) a_{n+1} + a_n ≤ 2 M₂ R_{n+1} a_{n+1}`. -/
theorem isDeep_cubeSeq_of_mem_deviationBonds {C : CubeSystem} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT}
    (hM₁ : M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {n : ℕ} {hk : n < C.k}
    (hR : 50 ≤ C.R (n + 1)) {c : (C.s (n + 1) hk).Idx} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) {y : Site (C.cellNum n)} (hy : y ∈ bondEnds b) :
    (cubeSeq C eMc M₁ heMc (n + 1) hk c).IsDeep (cubeSupport C (n + 1) hk c 4)
      (20 * C.L ^ eMc * C.L ^ (n + 1)) n ((C.M₂ * C.R (n + 1) : ℕ) : ℝ)
      ((C.cells n hk.le).centre y) := by
  have hpos : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  have hn : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
  have hMc : C.L ^ eMc ≤ C.M₂ := Nat.pow_le_pow_right C.L_pos hM₂
  have hMc1 : 1 ≤ C.L ^ eMc := pow_pos C.L_pos _
  have hMR : 50 * C.L ^ eMc ≤ C.M₂ * C.R (n + 1) := by
    rw [Nat.mul_comm 50]
    exact Nat.mul_le_mul hMc hR
  -- `□'^{∼2}` is two layers of cubes of `𝗆_{n+1}` from the complement of `□'^{∼4}`
  have h₀ : DistGE (2 * (C.m (n + 1) hk).side) (cubeSupport C (n + 1) hk c 2)
      (cubeSupport C (n + 1) hk c 4)ᶜ :=
    (C.m (n + 1) hk).distGE_unionSites_enlargeIter _ 2 2
  have hside : C.M₂ * C.R (n + 1) * C.L ^ (n + 1) + 20 * C.L ^ eMc * C.L ^ (n + 1) +
      2 * C.L ^ (n + 1) + C.L ^ n ≤ 2 * (C.m (n + 1) hk).side := by
    have hm : (C.m (n + 1) hk).side = C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := C.m_side hk
    have h := Nat.mul_le_mul_right (C.L ^ (n + 1)) (show 20 * C.L ^ eMc + 3 ≤
      C.M₂ * C.R (n + 1) by omega)
    rw [hm]
    nlinarith
  have hdist : DistGE (C.M₂ * C.R (n + 1) * C.L ^ (n + 1) + 20 * C.L ^ eMc * C.L ^ (n + 1) +
      2 * C.L ^ (n + 1)) (cubeSupport C (n + 1) hk c 4)ᶜ {(C.cells n hk.le).centre y} :=
    ((h₀.mono hside Subset.rfl Subset.rfl).siteNbhd.mono le_rfl
      (singleton_subset_iff.2 (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
        (Scales.stepStarBonds_subset _ _ _ hb) hy)) Subset.rfl).symm
  have hmem : (C.cells n hk.le).centre y ∈ cubeSupport C (n + 1) hk c 4 := by
    by_contra hxY
    exact disjoint_left.1 (hdist.disjoint (by omega)) (mem_compl.2 hxY) (mem_singleton_self _)
  refine DomainSeq.IsDeep.of_distGE (cubeSeq_Ω_succ C eMc M₁ heMc (n + 1) hk c) hmem ?_ hdist
  rw [cubeSeq, minimalSeq_Ω, minimalΩ_of_le n.le_succ]
  refine mem_minimalDomain_of_distGE (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega)
    (hdist.mono ?_ Subset.rfl Subset.rfl)
  have hdepth := minimalDepth_le_twenty_mul (S := C.toScales) (eMc := eMc) hM₁ n
  have hle : 20 * C.L ^ eMc * C.L ^ n ≤ 20 * C.L ^ eMc * C.L ^ (n + 1) :=
    Nat.mul_le_mul_left _ hn
  exact hdepth.trans (hle.trans (by omega))

/-! ### `lem:localised-background`(iii) with `Y = □'^{∼4}` -/

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants} {C : CubeSystem}

/-- **`R₂ M₁ ≤ M_c` beyond a bound**: `R₂ M₁ = R₂ L^{eM₁} ≤ L^{eMc}` for `eMc ≥ eM₁ + R₂`, as
`R₂ ≤ L^{R₂}`.  The Core takes `M_c ≥ L R₂ M₁` (`eq:layer-condition`). -/
theorem R₂_mul_M₁_le_pow (K : MinimiserConstants G r L) {eMc : ℕ} (h : K.eM₁ + K.R₂ ≤ eMc) :
    K.R₂ * K.M₁ ≤ L ^ eMc :=
  calc K.R₂ * K.M₁ ≤ L ^ K.R₂ * L ^ K.eM₁ :=
        Nat.mul_le_mul_right _ (Nat.lt_pow_self K.one_lt_L).le
    _ = L ^ (K.eM₁ + K.R₂) := by rw [← pow_add, Nat.add_comm]
    _ ≤ L ^ eMc := Nat.pow_le_pow_right (by have := K.one_lt_L; omega) h

/-- **`lem:localised-background`(iii) with `Y = □'^{∼4}`** (Core, the proof of `lem:old-tests`(iii),
`eq:localised-background` with `d = M₂ R_{n+1}`): at numbers `Q` of the lemma, for a sequence of
domains `D` of the order `n + 1` of a cube system with a support `W` and data regular on `W` with
a constant `ε'`, `4 B₃ ε' ≤ a^v_1` and `ε' ≤ a_∘`, whose layers `n + 1` and `n` in `W` are
`V_{n+1}` and `V_n`, and for a cube `□'` of `𝗌_{n+1}` with `□'^{∼4} ⊆ W ∩ Ω_{n+1}`,
`‖M^n(U_{n+1})(b) M^n(U')(b)⁻¹ - 1‖ ≤ K₃ ρ(M₂ R_{n+1})`, `ρ(d) = 4 C_c C_s B₃ ε' e^{-δ₂ d/2}`, at
the bonds `b ∈ (□'^{∼2})^*`.  Here `U_{n+1}` is the minimal configuration of the sequence on `W`
and `U' = U_{n+1,□'}(V_{n+1})` that of the cube, in the axial gauge of the mean transports, for
`R₂ M₁ ≤ M_c ≤ M₂` and `R_{n+1} ≥ 50`.

The sequence and the minimal sequence of `□'^{∼4}` form a setting of the lemma
(`isLocalisedBackgroundSetting_minimalSeq`), the minimiser `U_Y` of the lemma is `U'`
(`axialMinimiser_mixedData_eq_of_subset`), and the ends of the bonds are points of its part (ii)
(`isDeep_cubeSeq_of_mem_deviationBonds`). -/
theorem IsLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le
    (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q) (hL : C.L = L) {heMc : eMc ≤ C.mT}
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    {D : DomainSeq C.toScales e he R} (hfits : K.Fits D) (heMc_le : eMc ≤ e)
    (hR : 27 ≤ R) {heM₁ : K.eM₁ ≤ C.mT + C.k} {W : D.Support K.eM₁ heM₁ K.R₂} {n : ℕ}
    {hk : n < C.k} (hD : D.Ω (n + 2) = ∅) (hR50 : 50 ≤ C.R (n + 1)) {V : Data G C.toScales}
    {V' : GField G (C.cellNum (n + 1))} {Vn : GField G (C.cellNum n)} {ε : ℝ}
    (hV : IsRegularData hr D W.sites V ε) (hε : 0 ≤ ε) (h4 : 4 * K.B₃ * ε ≤ K.a₁v)
    (hεQ : ε ≤ Q.aCirc) (hV' : D.EqOnLayer W.sites (n + 1) hk (V (n + 1)) V')
    (hVn : D.EqOnLayer W.sites n hk.le (V n) Vn) {𝔱 : TransportRule G C.toScales}
    (h𝔱 : 𝔱 = TransportRule.mean C.toScales hr hG) {c : (C.s (n + 1) hk).Idx}
    (hcW : cubeSupport C (n + 1) hk c 4 ⊆ W.sites)
    (hcΩ : cubeSupport C (n + 1) hk c 4 ⊆ D.Ω (n + 1)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (evaluationField hr D W.sites hG 𝔱 K.a₀v K.a₁v n hk V)
        (evaluationField hr (cubeSeq C eMc K.M₁ heMc (n + 1) hk c)
          (cubeSupport C (n + 1) hk c 4) hG 𝔱 K.a₀v K.a₁v n hk (cubeData C hr (n + 1) hk V')) b ≤
      ENNReal.ofReal (Q.K₃ * Q.ρ (K.B₃ * ε) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ)) := by
  have : NeZero R := ⟨by omega⟩
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hfits' := fits_cubeSeq (K := K) (heMc := heMc) (hj := hk) (c := c) hL hMc
  subst hL
  have hMc' : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc := hMc
  have hX := isLocalisedBackgroundSetting_minimalSeq
    (Y := cubeSeqSupport C (heMc := heMc) (hj := hk) (c := c) (heM₁ := heM₁) K.R₂_pos hMc' hM₂)
    hfits hfits' heMc_le hR hD hM₁ hcΩ Subset.rfl hcW hV hε h4 hV' hVn
  rw [bondDeviation_comm]
  exact hQ.bondDeviation_fieldAverage_le h𝔱 hX hεQ
    ((SupportField.restrict_extend _ _).trans (axialMinimiser_mixedData_eq_of_subset hcΩ
      (isUnion_cubeSupport C (n + 1) hk c 4) minimalSeq_Ω_one_subset
      (cubeSeq_Ω_succ C eMc K.M₁ heMc (n + 1) hk c)).symm)
    fun z hz ↦ isDeep_cubeSeq_of_mem_deviationBonds hM₁ hM₂ hR50 hb hz

/-! ### Part (iii) of `lem:old-tests` -/

variable {H : HistoryTests C G} {O : OldTestsConstants} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
  {V : Data G C.toScales} {heM₁ : K.eM₁ ≤ C.mT + C.k}
  {W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂} {ε : ℝ}

/-- **`lem:localised-background`(iii) at a cube of the new region of a step** (Core, the proof of
`lem:old-tests`(iii), `eq:localised-background` with `d = M₂ R_{n+1}`): at numbers `Q` of
`lem:localised-background`, for the tests of a cube system with the numbers `K` and the block
size `M_c`, `R₂ M₁ ≤ M_c`, at a step under the hypotheses of `lem:old-tests` on the numbers and
the regularity of the new data with `ε' = 2 L² (1 + κ_s) ε̂` on `W` (`OldTestsNewRegular`), with
`4 B₃ ε' ≤ a^v_1` and `ε' ≤ a_∘`: for a cube `□'` of `𝗌_{n+1}` with `□'^{∼4} ⊆ Ω_{n+1}` and
`b ∈ (□'^{∼2})^*`, `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ K₃ ρ(M₂ R_{n+1})`,
`ρ(d) = 4 C_c C_s B₃ ε' e^{-δ₂ d/2}`.  It is
`IsLocalisedBackgroundConstants.bondDeviation_cubeMinimiser_le` for the new sequence of the step,
whose domain `Ω_{n+1}` is the region of the choice and whose support contains `Ω^∼_{n+1}`, with
its data `V_n` and `V_{n+1} = M(V_n)` (`Data.afterStep`); the rule of the tests is the rule `m`
(`OldTestsParams.usesMeanTransports`). -/
theorem IsLocalisedBackgroundConstants.bondDeviation_cubeReferenceField_le
    (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q) (hL : C.L = L) {heMc : eMc ≤ C.mT}
    (hH : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hnum : H.OldTestsNumbers O n) (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε)
    (h4 : 4 * K.B₃ * H.newDataConstant ε ≤ K.a₁v) (hεQ : H.newDataConstant ε ≤ Q.aCirc)
    {c : (C.s (n + 1) hk).Idx}
    (hc : cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites σ.region)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn)
        (H.cubeTest.cubeReferenceField H.𝔱 n hk c
          (stepAverage C.toScales H.cubeTest.hr n hk Vn)) b ≤
      ENNReal.ofReal (Q.K₃ * Q.ρ (K.B₃ * H.newDataConstant ε) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ)) := by
  have hM₂ : eMc ≤ C.eM₂ := by
    have h := hnum.eMc_le_eM₂
    rwa [hH] at h
  have heM : eMc ≤ C.eM := hM₂.trans ((Nat.le_add_right _ 2).trans C.eM₂_add_two_le)
  have hΩ : (ℓ.step σ hLR).Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region :=
    Label.step_Ω_succ σ hLR
  have hcW : cubeSupport C (n + 1) hk c 4 ⊆ W.sites :=
    (hc.trans (CubeGrid.unionSites_mono (Cubes.subset_enlarge _))).trans hreg.enlarge_subset
  -- The tests `H.cubeTest` occur in the types of the terms of the goal (its radius
  -- `H.cubeTest.hr` and Lie input, in the data, the minimisers and the reference field), so that
  -- rewriting with `hH` fails on the motive: the goal is stated for tests `T` equal to those of
  -- `K`, and the equality is substituted.
  have key : ∀ T : CubeTestParams C G, T = K.cubeTestParams hr hG C eMc heMc →
      ∀ 𝔱 : TransportRule G C.toScales, 𝔱 = TransportRule.mean C.toScales T.hr T.hG →
      IsRegularData T.hr (ℓ.step σ hLR).toDomainSeq W.sites (Data.afterStep T.hr n hk V Vn)
        (H.newDataConstant ε) →
      bondDeviation
        (evaluationField T.hr (ℓ.step σ hLR).toDomainSeq W.sites T.hG 𝔱 T.a₀v T.a₁v n hk
          (Data.afterStep T.hr n hk V Vn))
        (T.cubeReferenceField 𝔱 n hk c (stepAverage C.toScales T.hr n hk Vn)) b ≤
        ENNReal.ofReal
          (Q.K₃ * Q.ρ (K.B₃ * H.newDataConstant ε) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ)) := by
    rintro T rfl 𝔱 h𝔱 hV
    exact hQ.bondDeviation_cubeMinimiser_le hL hMc hM₂
      (fits_of_le hL heMc hMc (by norm_num) heM _) heM le_rfl
      ((ℓ.step σ hLR).Ω_of_lt _ (by omega)) hnum.fifty_le_R hV
      (hreg.toOldTestsParams.newDataConstant_nonneg hnum) h4 hεQ
      (by rw [Data.afterStep_succ]) (by rw [Data.afterStep_self]) h𝔱 hcW (hc.trans hΩ.superset) hb
  exact key _ hH _ hreg.usesMeanTransports hreg.isRegularData

/-- **`lem:old-tests`(iii), first claim, at small numbers** (Core, the proof of (iii)): at
numbers `Q` of `lem:localised-background` for the numbers `K` and the block size `M_c`, part (iii)
of `lem:old-tests` holds at numbers `O` with `10 B₃ L² c₈ ≤ a^v_1`, `3 L² c₈ ≤ a_∘`, a rate
`δ₂(O) ≤ 2 δ₂` and `C₁₂ ≥ 10 K₃ C_c C_s B₃ L²`, for the tests of every cube system with the
numbers `K` and `M_c`, `R₂ M₁ ≤ M_c`.

"The constant `ε'` satisfies `4 B₃ ε' ≤ a^v_1` by the choice of `c₈` [...], and
`ε' ≤ 3 L² c₈ ≤ a_∘` for `c₈` small" (`IsC₈Choice.four_mul_B₃_mul_newDataConstant_le`,
`OldTestsParams.newDataConstant_le`); "`eq:localised-background` with `d = M₂ R_{n+1}` gives
`‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ 4 K₃ C_c C_s B₃ ε' e^{-½ δ₂ M₂ R_{n+1}}
≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂` [...] for `C₁₂ ≥ 8 K₃ C_c C_s B₃ L² (1 + κ_s)`"
(`bondDeviation_cubeReferenceField_le`), with `1 + κ_s ≤ 5/4`.  The tests of
`def:step-regions`(i) are not used. -/
theorem IsLocalisedBackgroundConstants.referenceFieldHolds
    (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q)
    (h10 : 10 * K.B₃ * L ^ 2 * O.c₈ ≤ K.a₁v) (h3 : 3 * (L : ℝ) ^ 2 * O.c₈ ≤ Q.aCirc)
    (hδ : O.δ₂ ≤ 2 * Q.δ₂) (hC : 10 * Q.K₃ * Q.Cc * Q.Cs * K.B₃ * L ^ 2 ≤ O.C₁₂)
    (hL : C.L = L) {heMc : eMc ≤ C.mT} (hH : H.cubeTest = K.cubeTestParams hr hG C eMc heMc)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) : O.ReferenceFieldHolds H K.eM₁ K.R₂ := by
  refine ⟨fun n hk ℓ σ hLR Vn V heM₁ W ε hnum _ hreg c hc b hb ↦ ?_⟩
  have hO : K.IsC₈Choice hr hG eMc O := ⟨h10, Q, hQ, h3⟩
  have hLR' : (C.L : ℝ) = L := by exact_mod_cast hL
  have hε₀ : 0 ≤ ε := (hreg.toOldTestsParams.pos hnum).le
  have hB : 0 ≤ K.B₃ := K.B₃_nonneg
  have hCB : 0 ≤ Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃) :=
    mul_nonneg Q.K₃_nonneg (mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg hB)
  -- `ε' ≤ (5/2) L² ε̂`, by `κ_s ≤ ¼`
  have hε' : H.newDataConstant ε ≤ 5 / 2 * (L : ℝ) ^ 2 * ε := by
    have hκ := hnum.κs_le
    have h0 : 0 ≤ (L : ℝ) ^ 2 * ε := by positivity
    rw [HistoryTests.newDataConstant, hLR']
    nlinarith [mul_le_mul_of_nonneg_left hκ h0]
  refine (hQ.bondDeviation_cubeReferenceField_le hL hH hMc hnum hreg
    (hO.four_mul_B₃_mul_newDataConstant_le hL hnum hreg.toOldTestsParams)
    ((hreg.toOldTestsParams.newDataConstant_le hnum).trans (hLR' ▸ h3)) hc hb).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hMR : (0 : ℝ) ≤ C.M₂ * C.R (n + 1) := by positivity
  have hexp : Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))) ≤
      Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)) / 4) := by
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hδ hMR]
  rw [LocalisedBackgroundConstants.ρ, OldTestsConstants.tailBound]
  calc Q.K₃ * (4 * Q.Cc * Q.Cs * (K.B₃ * H.newDataConstant ε) *
        Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))))
      = Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃) * H.newDataConstant ε *
        Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))) := by ring
    _ ≤ Q.K₃ * (4 * Q.Cc * Q.Cs * K.B₃) * (5 / 2 * (L : ℝ) ^ 2 * ε) *
        Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)) / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hε' hCB) hexp (Real.exp_pos _).le
        (mul_nonneg hCB (by positivity))
    _ = 10 * Q.K₃ * Q.Cc * Q.Cs * K.B₃ * (L : ℝ) ^ 2 *
        Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)) / 4) * ε := by ring
    _ ≤ O.C₁₂ * Real.exp (-(O.δ₂ * C.M₂ * C.R (n + 1)) / 4) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hε₀

/-- **`lem:old-tests`(iii), first claim** (Core): for a compact connected group `G` and numbers
`K` at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a
bound, numbers `O₀` of the lemma such that its part (iii) (`OldTestsConstants.ReferenceFieldHolds`)
holds at all numbers `O ≤ O₀` (a smaller `c₈`, a smaller rate `δ₂`, a larger `C₁₂`) for the tests
of every cube system with the numbers `K` and `M_c`.

The numbers `O₀` are `c₈ = min(a^v_1/(10 B₃ L²), a_∘/(3 L²))`, `C₁₂ = 10 K₃ C_c C_s B₃ L²` and the
rate `δ₂` of numbers of `lem:localised-background`
(`exists_isLocalisedBackgroundConstants`, `IsLocalisedBackgroundConstants.referenceFieldHolds`);
the bound on `M_c` is that of these numbers, and `R₂ M₁ ≤ M_c` (`R₂_mul_M₁_le_pow`). -/
theorem IsMinimalOrbit.exists_referenceFieldHolds [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O₀ : OldTestsConstants, ∀ O ≤ O₀,
      ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
        H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.ReferenceFieldHolds H K.eM₁ K.R₂ := by
  obtain ⟨e₀, h₀⟩ := hK.exists_isLocalisedBackgroundConstants
  refine ⟨max e₀ (K.eM₁ + K.R₂), fun eMc he ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := h₀ eMc (le_of_max_le_left he)
  have hL : (0 : ℝ) < L := by have := K.one_lt_L; positivity
  have hB := K.one_le_B₃
  have hB' : (0 : ℝ) < 10 * K.B₃ * L ^ 2 := by positivity
  have hL' : (0 : ℝ) < 3 * L ^ 2 := by positivity
  have hC₀ : 0 ≤ 10 * Q.K₃ * Q.Cc * Q.Cs * K.B₃ * (L : ℝ) ^ 2 := by
    have h := mul_nonneg Q.K₃_nonneg (mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg K.B₃_nonneg)
    nlinarith [mul_nonneg h (sq_nonneg (L : ℝ))]
  refine ⟨{ c₈ := min (K.a₁v / (10 * K.B₃ * L ^ 2)) (Q.aCirc / (3 * L ^ 2))
            C₁₂ := 10 * Q.K₃ * Q.Cc * Q.Cs * K.B₃ * (L : ℝ) ^ 2
            δ₂ := Q.δ₂
            c₈_pos := lt_min (div_pos K.a₁v_pos hB') (div_pos Q.aCirc_pos hL')
            C₁₂_nonneg := hC₀
            δ₂_pos := Q.δ₂_pos }, fun O hO C H hCL heMc hH ↦ ?_⟩
  obtain ⟨hc₈, hδ₂, hC₁₂⟩ := hO
  refine hQ.referenceFieldHolds ?_ ?_ (hδ₂.trans (by linarith [Q.δ₂_pos])) hC₁₂ hCL hH
    (hCL ▸ K.R₂_mul_M₁_le_pow (le_of_max_le_right he))
  · have h := hc₈.trans (min_le_left _ _)
    rw [le_div_iff₀ hB'] at h
    linarith
  · have h := hc₈.trans (min_le_right _ _)
    rw [le_div_iff₀ hL'] at h
    linarith

end MinimiserConstants

end WilsonLoop

end CoreLean

end
