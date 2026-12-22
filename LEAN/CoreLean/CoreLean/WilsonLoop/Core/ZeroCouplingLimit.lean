import CoreLean.WilsonLoop.Core.ChainTorusSides
import CoreLean.WilsonLoop.Core.LevelFunctionDilation
import CoreLean.WilsonLoop.Core.LevelRegularTerms

/-!
# The coefficients at zero coupling in infinite volume

[WL] `lem:infinite-volume`(iii): the coefficient `b_{n+1}` of the step `n + 1` at zero coupling,
the limit of the moments of the family of order zero along the chain `𝔗_∞`
(`zeroCouplingCoeff`), differs from the moment on every torus which admits the step by at most the
bound `2 C_* M^6 C_9 E_0 e^{-δ_4 ℓ_𝕋/(4 a_{n+1})}` of Core `cor:infinite-volume-coefficient`
(`eq:infinite-volume-coefficient`), with `δ_4 = (4M)^{-1}`.  This file states that rate, carries it
to every level `j + 1 ≤ n + 1` of the tori of the chain for the step `n + 1`, the form in which the
proof of Supplement `S-prop:gaussian-total` uses it, and derives from it that the limit exists.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMoment P n m j`: the moment
  `β(f_{j+1}) = Σ_x Π_{12}(x) x₁ x₂` of the functional of the level `j + 1` on the torus `𝕋_m` of
  the chain for the step `n + 1`; at the last level it is `β(F_m) = zeroCouplingMoment P n m`
  (`levelMoment_last`).

## Main statements

* `CoreLean.WilsonLoop.exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`: the rate of [WL]
  `lem:infinite-volume`(iii), `|β(F_m) - b_{n+1}| ≤ C e^{-ℓ_𝕋/(16 M a_{n+1})}` on the tori of the
  chain which admit the step `n + 1`, from the chain of functions given by regular terms
  (`exists_regularTermsChain_levelFunction`, which rests on the sorried families of order zero,
  `exists_localRegularTerms_normalisationFamily_chain`) and Core `cor:infinite-volume-coefficient`
  for it (`RegularTermsChain.exists_abs_polarisationBeta_sub_le`).
* `CoreLean.WilsonLoop.RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le`: that rate,
  in the regime, for the coefficients of every chain of functions of the unit fields given by
  regular terms on the tori of the step `n + 1`, with one constant for all the chains;
  `RegularTermsChain.eventually_exists_tendsto_polarisationBeta`: the coefficients of functions
  which form such a chain from every torus which admits the step on converge at that rate.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.tendsto_exp_neg_cellNum_div`: the rate tends to `0` along
  the chain; `tendsto_of_abs_sub_le_exp_neg_cellNum`: numbers which approach `b` at that rate
  converge to `b`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment`: the moment of the
  level `j + 1` on `𝕋_m` of the step `n + 1` is the moment `β(F_{m+n-j})` of the step `j + 1`, on
  the same torus (the change of units, `Core/LevelFunctionDilation.lean`).
* `CoreLean.WilsonLoop.exists_abs_levelMoment_sub_zeroCouplingCoeff_le`: the rate at every level,
  `|β(f_{j+1}) - b_{j+1}| ≤ C e^{-ℓ_𝕋/(16 M a_{j+1})}`, from the two.
* `CoreLean.WilsonLoop.exists_abs_levelMoment_sub_zeroCouplingCoeff_le_uniform`: the same bound
  uniformly in the step and the level, `C e^{-L^{m+1}/8}`, the side of `𝕋_m` in the units of the
  step being at least `2L^{e+m+1}`.
* `CoreLean.WilsonLoop.tendsto_zeroCouplingMoment`, `exists_tendsto_zeroCouplingMoment`: the moments
  `β(F_m)` converge to `b_{n+1}` along the chain.

## Implementation notes

* **The re-indexing.**  `b_{j+1}` is defined on the chain of the step `j + 1`
  (`Scales.torusChain` with `k = j + 1`), while the functional of the level `j + 1` lives on the
  tori of the chain of every later step `n + 1`, which have `k = n + 1`.  The two
  are the same physical tori (`𝕋_m` of the step `n + 1` is `𝕋_{m+n-j}` of the step `j + 1`,
  `Scales.cellNum_torusChain_add_sub`), but not the same `Scales`.  The source compares the moment
  on the torus `𝕋` of the step `k` with `b_j` directly ("by Paper, Lemma `P-lem:infinite-volume`
  (iii)", the proof of `S-prop:gaussian-total`); here the analytic statement is the source's, at
  the step itself (`exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`), and the
  identification of the moments of the two chains is the separate statement
  `levelMoment_eq_zeroCouplingMoment`, the dilation covariance of the construction (the two
  readings of the torus are in the units `a_{n+1} = 1` and `a_{j+1} = 1`), which the source uses
  as a change of units.  The statement at every level needs no transport between different
  `Scales`; its proof uses the identification.
* **The quantities of the rate.**  In the units of `a_{n+1}` the side `ℓ_𝕋 / a_{n+1}` of the torus
  is the number `(P.chainScales n m).cellNum (n + 1)` of points per side of `T^{(n+1)}`
  (`Scales.cellNum`, `Scales.AdmitsStep`), and `M = L^e` is the block size of the setting.  With
  `δ_4 = (4M)^{-1}` (the proof of Core `lem:polarisation-covering`) the exponent of
  `eq:infinite-volume-coefficient` is `δ_4 ℓ_𝕋 / (4 a_{n+1}) = cellNum (n + 1) / (16 L^e)`, as
  stated.  The statement asserts only that some constant `C ≥ 0` exists, uniform in the step and
  the torus.  The source's constant is `2 C_* M^6 C_9 E_0`; the proof gives
  `C = N (6 e + 2 C_* M^6 C_9 E_0)`, with upstream's constants `C_*`, `C_9 E_0 = polC9` and
  `e = polarisationMomentConst` (`RegularTermsChain.exists_abs_polarisationBeta_sub_le`).  The
  factor `N` comes from the normalisations: our kernel is that of the scalar product
  `Re tr XY = N⁻¹ Tr XY`, so it is `N Re` of upstream's (`polarisationKernel_eq`).  The term `6 e`
  comes from the change of directions: our `β` is the moment in the directions `0, 1`, upstream's
  in `1, 2`, and the two agree up to upstream's error `6 e e^{-δ_4 ℓ_𝕋/(4 a_{n+1})}` of Core
  `prop:polarisation`(iv) (`abs_polarisationBeta_sub_le`).  All these numbers depend on `L`, `G`,
  `M` and on the constants of the family of order zero, which are those of Core
  `thm:small-field-step` at every step (Supplement `S-lem:zero-order-family`).
* **The rate.**  Upstream's rate is `δ₄ = ¼ min{δ, M⁻¹}`, with a number `δ` which depends on the
  sequence of domains `R₀` and the derived constants `P₀` only; these are fixed before the regime
  (`exists_regularTermsChain_levelFunction`), so that in the regime `M = L^e ≥ δ⁻¹` and
  `δ₄ = (4M)⁻¹`, the Core's (`def:block-size`, `δ₆ M ≥ 1`).
* **The group.**  The statements keep the Core's compact connected group with a simple Lie algebra
  (`G.IsSimple`), which Core `prop:polarisation`, `lem:polarisation-covering`,
  `cor:infinite-volume-coefficient` and `thm:small-field-step` assume.  The polarisation
  coefficient here (`polarisationCoeff`) averages over a basis of `𝔤` and is defined without it,
  so the rate may hold without simplicity; dropping the hypothesis is left to the proof of the
  rate.

## References

* [WL] `lem:infinite-volume`(iii), `eq:beta-definition`, `eq:beta-split`, Section 4.1.
* Core `cor:infinite-volume-coefficient`, `eq:infinite-volume-coefficient`,
  `lem:polarisation-covering`.
* Supplement `S-lem:zero-order-family`, the proof of `S-prop:gaussian-total` ("The symbols").
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The moment of the level `j + 1`** on the torus `𝕋_m` of the chain for the step `n + 1`:
`β(f_{j+1}) = Σ_x Π_{12}(x) x₁ x₂` ([WL] `eq:polarisation-coefficient`, `polarisationBeta`) of the
functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the level (`levelFunction`), in the units
of `a_{j+1}`: by [WL] `lem:zero-coupling-family`, the moment of the family `𝐄^{(j+1)}_0` of order
zero of the step `j + 1` on that torus.  At the last level it is `β(F_m)` (`levelMoment_last`). -/
def levelMoment (n m : ℕ) (j : Fin (n + 1)) : ℝ :=
  polarisationBeta (d := 2) (P.levelFunction n m j)

/-- The moment of the last level is `β(F_m)`. -/
@[simp]
theorem levelMoment_last (n m : ℕ) : P.levelMoment n m (Fin.last n) = zeroCouplingMoment P n m :=
  rfl

/-- **The moment of the level `j + 1` on `𝕋_m` of the step `n + 1` is `β(F_{m+n-j})` of the step
`j + 1`**, on a torus which admits the step `n + 1` ([WL], the proof of `lem:infinite-volume`: the
change of units).  The two tori have the same lattices `T^{(i)}`
(`Scales.cellNum_torusChain_add_sub`), and the objects of the level `j + 1` (the torus sequence
`𝕋 = Ω_1 = ⋯ = Ω_{j+1}`, the moved minimiser `U_{j+1}(e^{iB})`, the normalisation `Z^{(j)}`) are
read on them in two scales, with `k = n + 1` and `k = j + 1` steps, in the units `a_{n+1} = 1` and
`a_{j+1} = 1`: every length of the second reading is `L^{n-j}` times that of the first.

The proof is the dilation covariance of the construction (`levelFunction_eq_comp`).  The minimiser
is the same field in the two readings (`levelMinimiser_eq_cast`): it is identified by its
uniqueness under the hypotheses of `thm:minimiser`, which the admissibility of the step gives on
the torus of the step `n + 1` (`fitsBlock_of_admitsStep`).  The normalisation `Z^{(j)}` is the same
number (`Scales.IsDilation.gaussianNormalisation_cast`): the form `Δ^{(j)}` of Core `eq:unit-form`
is of degree `0` under the dilation (`UnitFormData.IsDilation.unitForm_eq`), the pairing
`Σ_c a_c⁴` against `(Q G_1 Q^*)^{-1} - 𝖺 ∼ a^{-2}` on `a_j^{-1} B`, the current term
`a_0⁴ ⟨H_1 ⋯, J⟩` with `H_1 ∼ a⁰` and `J ∼ a_0^{-3}`, and the unscaled gauge fixing `𝐆^{(2)}`.  The
coefficient `β` is invariant under the transport of the unit fields
(`polarisationBeta_comp_bondCastEquiv`).  At the last level the statement is `levelMoment_last`. -/
theorem levelMoment_eq_zeroCouplingMoment {n m : ℕ}
    (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (j : Fin (n + 1)) :
    P.levelMoment n m j = zeroCouplingMoment P j (m + (n - j)) := by
  rw [levelMoment, P.levelFunction_eq_comp h j]
  exact polarisationBeta_comp_bondCastEquiv _ _

/-- The factor of the rate at the level `i ≤ n + 1` of `𝕋_m`, `e^{-cellNum i / (16 L^e)}`, is at
most `e^{-L^{m+1}/8}`, the factor of the step `n + 1`: `T^{(i)}` has at least the `2L^{e+m+1}`
points per side of `T^{(n+1)}` (`Scales.cellNum_succ_torusChain_le_cellNum`). -/
theorem exp_neg_cellNum_div_le {n m i : ℕ} (hi : i ≤ n + 1) :
    Real.exp (-((P.chainScales n m).cellNum i : ℝ) / (16 * L ^ P.e)) ≤
      Real.exp (-((L : ℝ) ^ (m + 1) / 8)) := by
  have hL : (0 : ℝ) < L ^ P.e := pow_pos (by exact_mod_cast P.odd_L.pos) _
  have hle : (2 * L ^ (P.e + m + 1) : ℝ) ≤ (P.chainScales n m).cellNum i := by
    exact_mod_cast Scales.cellNum_succ_torusChain_le_cellNum hi
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  calc (L : ℝ) ^ (m + 1) / 8 * (16 * L ^ P.e) = 2 * L ^ (P.e + m + 1) := by ring
    _ ≤ _ := hle

/-- **The factor of the rate tends to `0` along the chain**: `e^{-cellNum i / (16 L^e)} → 0` for
every lattice `T^{(i)}`, whose side tends to infinity (`Scales.tendsto_cellNum_torusChain`). -/
theorem tendsto_exp_neg_cellNum_div (n i : ℕ) :
    Tendsto (fun m ↦ Real.exp (-((P.chainScales n m).cellNum i : ℝ) / (16 * L ^ P.e))) atTop
      (𝓝 0) := by
  have hL : (0 : ℝ) < 16 * L ^ P.e := by have := P.odd_L.pos; positivity
  simp_rw [neg_div]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop.comp (Scales.tendsto_cellNum_torusChain i)).atTop_div_const hL)

/-- **Numbers on the tori of the chain converge at the rate of the chain**: if `u_m` is within
`C e^{-cellNum i / (16 L^e)}` of `b` on all tori `𝕋_m` of the chain from some `m` on, then
`u_m → b` (`tendsto_exp_neg_cellNum_div`). -/
theorem tendsto_of_abs_sub_le_exp_neg_cellNum {n i : ℕ} {u : ℕ → ℝ} {b C : ℝ}
    (h : ∀ᶠ m in atTop, |u m - b| ≤
      C * Real.exp (-((P.chainScales n m).cellNum i : ℝ) / (16 * L ^ P.e))) :
    Tendsto u atTop (𝓝 b) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) h <| by
    simpa using (P.tendsto_exp_neg_cellNum_div n i).const_mul C

/-- `tendsto_of_abs_sub_le_exp_neg_cellNum` for a bound on the tori `𝕋_m, 𝕋_{m+1}, …`. -/
theorem tendsto_of_abs_sub_le_exp_neg_cellNum_add {n i : ℕ} (m : ℕ) {u : ℕ → ℝ} {b C : ℝ}
    (h : ∀ k, |u (m + k) - b| ≤
      C * Real.exp (-((P.chainScales n (m + k)).cellNum i : ℝ) / (16 * L ^ P.e))) :
    Tendsto u atTop (𝓝 b) :=
  P.tendsto_of_abs_sub_le_exp_neg_cellNum <| eventually_atTop.2 ⟨m, fun m' hm' ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm'
    exact h k⟩

/-- **The numbers which the chains from different tori approach are the same**: if from every torus
`𝕋_m` which admits the step `n + 1` on, the numbers `u_m, u_{m+1}, …` approach some number at the
rate `C e^{-cellNum (n + 1) / (16 L^e)}`, then `u_m` converges to a number `b`, and is within that
rate of `b` on every torus which admits the step.  Some torus does
(`Scales.eventually_admitsStep_torusChain`). -/
theorem exists_tendsto_of_abs_sub_le_exp_neg_cellNum_add {n : ℕ} {u : ℕ → ℝ} {C : ℝ}
    (h : ∀ m, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∃ b, ∀ k, |u (m + k) - b| ≤
      C * Real.exp (-((P.chainScales n (m + k)).cellNum (n + 1) : ℝ) / (16 * L ^ P.e))) :
    ∃ b, Tendsto u atTop (𝓝 b) ∧ ∀ m, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      |u m - b| ≤ C * Real.exp (-((P.chainScales n m).cellNum (n + 1) : ℝ) / (16 * L ^ P.e)) := by
  obtain ⟨m₀, hm₀⟩ := (Scales.eventually_admitsStep_torusChain (hL := P.odd_L)
    (h3 := P.three_le_L) (n := n) (e := P.e)).exists
  obtain ⟨b, hb⟩ := h m₀ hm₀
  have hlim := P.tendsto_of_abs_sub_le_exp_neg_cellNum_add m₀ hb
  refine ⟨b, hlim, fun m hm ↦ ?_⟩
  obtain ⟨b', hb'⟩ := h m hm
  obtain rfl := tendsto_nhds_unique (P.tendsto_of_abs_sub_le_exp_neg_cellNum_add m hb') hlim
  exact hb' 0

end ZeroCouplingSetting

open Lattices RetainedSmallField in
/-- **The rate along the chain in the regime** (Core `cor:infinite-volume-coefficient`,
`eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`, `M = L^e`): for good derived constants `P₀`
at a sequence of domains `R₀` with blocking factor `L`, in the regime, for all constants
`α₀, α₁, E₀ > 0`, `κ ≥ κ₁ + 2⁷` there is a number `C ≥ 0` such that, for every step `n + 1` and
every torus `𝕋_m` of its chain, the coefficients `β(f_i)` of a chain of functions `f_i` of the unit
fields of the step on `𝕋_{m+i}` given by regular terms with these constants (`RegularTermsChain`)
approach a number `b` at the rate `|β(f_i) - b| ≤ C e^{-cellNum (n + 1) / (16 M)}`.  It is
`RegularTermsChain.exists_abs_polarisationBeta_sub_le`, whose rate `δ₄ = ¼ min{δ, M⁻¹}` is `(4M)⁻¹`
in the regime, since `δ` depends on `R₀`, `P₀` only. -/
theorem RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ}
        {f : ∀ i : ℕ, (Fin 4 × Site ((P.chainScales n (m + i)).cellNum (n + 1)) →
          GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ},
        RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (n + 1)
          (c := fun i ↦ (P.chainScales n (m + i)).cellNum (n + 1)) f →
        ∃ b : ℝ, ∀ i, |polarisationBeta (d := 2) (f i) - b| ≤
          C * Real.exp
            (-((P.chainScales n (m + i)).cellNum (n + 1) : ℝ) / (16 * L ^ P.e)) := by
  obtain ⟨δ, hδ, hcoeff⟩ := RegularTermsChain.exists_abs_polarisationBeta_sub_le
    G.lieInput_of_compactSpace (_root_.CoreLean.GaugeGroup.isClosed_mats G) G.isConnected_carrier
    hsimple R₀ P₀ hP₀
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2
    ⟨1, one_pos, ⌈δ⁻¹⌉₊, fun _ _ h ↦ h⟩] with P hδM α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ
  obtain ⟨C, hC, hcoeff⟩ := hcoeff P.e hα₀ hα₁ hE₀ hκ
  -- `δ₄ = ¼ min{δ, M⁻¹} = (4M)⁻¹`, since `δ` depends on `R₀`, `P₀` only and `M = L^e ≥ δ⁻¹`
  have hmin : min δ ((L : ℝ) ^ P.e)⁻¹ = ((L : ℝ) ^ P.e)⁻¹ := min_eq_right <|
    inv_le_of_inv_le₀ hδ <| (Nat.le_ceil _).trans (by exact_mod_cast hδM)
  refine ⟨C, hC, fun {n m f} r ↦ ?_⟩
  obtain ⟨b, hb⟩ := hcoeff r
  refine ⟨b, fun i ↦ ?_⟩
  have h : |polarisationBeta (d := 2) (f i) - b| ≤ C * Real.exp
      (-(((L : ℝ) ^ P.e)⁻¹ / 4) * (P.chainScales n (m + i)).cellNum (n + 1) / 4) := by
    have h := hb i
    rwa [hR₀, hmin] at h
  refine h.trans_eq (congrArg (C * Real.exp ·) ?_)
  field_simp
  ring

open Lattices RetainedSmallField in
/-- **The limit along the chain and its rate, in the regime** (Core
`cor:infinite-volume-coefficient`, `eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`,
`M = L^e`): for good derived constants `P₀` at a sequence of domains `R₀` with blocking factor `L`,
in the regime, for all constants `α₀, α₁, E₀ > 0`, `κ ≥ κ₁ + 2⁷` there is a number `C ≥ 0` such that
the following holds for every step `n + 1`.  Let `f_m` be functions of the unit fields of the step
on the tori `𝕋_m` of its chain such that, from every torus `𝕋_m` which admits the step on,
`f_m, f_{m+1}, …` is a chain of functions given by regular terms with these constants
(`RegularTermsChain`).  Then the coefficients `β(f_m)` converge to a number `b`, and
`|β(f_m) - b| ≤ C e^{-cellNum (n + 1) / (16 M)}` on every torus which admits the step.

On the chain from one torus this is
`RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le`; the chains from two tori have the
same limit (`ZeroCouplingSetting.exists_tendsto_of_abs_sub_le_exp_neg_cellNum_add`). -/
theorem RegularTermsChain.eventually_exists_tendsto_polarisationBeta [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}
        {f : ∀ m : ℕ, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ},
        (∀ m, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          Nonempty (RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (n + 1)
            (c := fun i ↦ (P.chainScales n (m + i)).cellNum (n + 1)) fun i ↦ f (m + i))) →
        ∃ b : ℝ, Tendsto (fun m ↦ polarisationBeta (d := 2) (f m)) atTop (𝓝 b) ∧
          ∀ m, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
            |polarisationBeta (d := 2) (f m) - b| ≤
              C * Real.exp (-((P.chainScales n m).cellNum (n + 1) : ℝ) / (16 * L ^ P.e)) := by
  filter_upwards [RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le hsimple hR₀ hP₀]
    with P hcoeff α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ
  obtain ⟨C, hC, hcoeff⟩ := hcoeff hα₀ hα₁ hE₀ hκ
  exact ⟨C, hC, fun hf ↦ P.exists_tendsto_of_abs_sub_le_exp_neg_cellNum_add fun m hm ↦
    (hf m hm).elim hcoeff⟩

/-- **The rate of the limit `b_{n+1}`** ([WL] `lem:infinite-volume`(iii) for the family of order
zero, with Supplement `S-lem:zero-order-family`, Core `cor:infinite-volume-coefficient` and
`lem:pair-terms`(iii)): in the regime there is a number `C ≥ 0` such that on every torus `𝕋_m` of
the chain which admits the step `n + 1` the moment `β(F_m)` differs from
`b_{n+1} = zeroCouplingCoeff P n` by at most

`C e^{-δ_4 ℓ_𝕋 / (4 a_{n+1})} = C e^{-cellNum (n + 1) / (16 M)}`,

Core `eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`, `M = L^e`, and `ℓ_𝕋 / a_{n+1}` the
number of points per side of `T^{(n+1)}`; the source's constant is `C = 2 C_* M^6 C_9 E_0`, with the
bound `E_0` of the family of order zero.  The tori are those of `𝔗_∞` which admit the step: the
shift of the chain drops only tori of side at most `2L^e < 64 L^e` in the units of `a_{n+1}`, which
admit no step.  The Lie algebra is simple, as in the Core; the polarisation coefficient of Lean
may make this unnecessary (`Core/ZeroCouplingLimit.lean`, implementation notes).

The proof: the functionals `F_m, F_{m+1}, …` of the tori from `𝕋_m` on form a chain of functions
given by regular terms (`exists_regularTermsChain_levelFunction`), so their coefficients converge at
that rate (`RegularTermsChain.eventually_exists_tendsto_polarisationBeta`, Core
`cor:infinite-volume-coefficient`), and the limit is `b_{n+1}`. -/
theorem exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        |zeroCouplingMoment P n m - zeroCouplingCoeff P n| ≤
          C * Real.exp (-((P.chainScales n m).cellNum (n + 1) : ℝ) / (16 * L ^ P.e)) := by
  refine ZeroCouplingSetting.eventually_regime_of_odd fun hL h49 ↦ ?_
  obtain ⟨R₀, P₀, hR₀, hP₀, hchain⟩ :=
    ZeroCouplingSetting.exists_regularTermsChain_levelFunction (G := G) hL h49 hsimple
  filter_upwards [hchain,
    RegularTermsChain.eventually_exists_tendsto_polarisationBeta hsimple hR₀ hP₀]
    with P ⟨α₀, α₁, E₀, κ, hα₀, hα₁, hE₀, hκ, hchain⟩ hcoeff
  obtain ⟨C, hC, hcoeff⟩ := hcoeff hα₀ hα₁ hE₀ hκ
  refine ⟨C, hC, fun n ↦ ?_⟩
  obtain ⟨b, hlim, hb⟩ := hcoeff (f := fun m ↦ P.levelFunction n m (Fin.last n))
    fun m hm ↦ hchain n m hm (Fin.last n)
  obtain rfl : zeroCouplingCoeff P n = b := zeroCouplingCoeff_eq_of_tendsto hlim
  exact hb

/-- **The rate of the limit `b_{j+1}` at every level** of the tori of the chain for the step
`n + 1` which admit that step:
`|β(f_{j+1}) - b_{j+1}| ≤ C e^{-δ_4 ℓ_𝕋 / (4 a_{j+1})} = C e^{-cellNum (j + 1) / (16 M)}`, the form
in which the proof of Supplement `S-prop:gaussian-total` uses [WL] `lem:infinite-volume`(iii) on the
torus of the step `n + 1`.  It is the rate `exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`
of the step `j + 1` on the torus `𝕋_{m+n-j}` of its chain, which is the same torus
(`Scales.cellNum_torusChain_add_sub`, `levelMoment_eq_zeroCouplingMoment`). -/
theorem exists_abs_levelMoment_sub_zeroCouplingCoeff_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        |P.levelMoment n m j - zeroCouplingCoeff P j| ≤
          C * Real.exp (-((P.chainScales n m).cellNum (j + 1) : ℝ) / (16 * L ^ P.e)) := by
  filter_upwards [exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le hsimple] with P ⟨C, hC, h⟩
  refine ⟨C, hC, fun n m hm j ↦ ?_⟩
  have hcell := Scales.cellNum_torusChain_add_sub (hL := P.odd_L) (h3 := P.three_le_L) (e := P.e)
    (m := m) j.is_le (j + 1)
  have hj : (P.chainScales j (m + (n - j))).AdmitsStep (L ^ P.e) (j + 1) := by
    unfold Scales.AdmitsStep
    rw [hcell]
    exact hm.of_le (Nat.succ_le_succ j.is_le)
  rw [P.levelMoment_eq_zeroCouplingMoment hm j]
  simpa only [hcell] using h j (m + (n - j)) hj

/-- **The rate of the limit `b_{j+1}`, uniformly in the step and the level**: the bound of
`exists_abs_levelMoment_sub_zeroCouplingCoeff_le` is at most `C e^{-L^{m+1}/8}` on the torus `𝕋_m`
of the chain for any step `n + 1`, since `T^{(j+1)}` has at least the `2L^{e+m+1}` points per side
of `T^{(n+1)}` (`Scales.cellNum_succ_torusChain_le_cellNum`).  This is the form in which the proof
of Supplement `S-prop:gaussian-total` uses [WL] `lem:infinite-volume`(iii), with an error which
depends on the side of the torus in the units of the step only. -/
theorem exists_abs_levelMoment_sub_zeroCouplingCoeff_le_uniform [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        |P.levelMoment n m j - zeroCouplingCoeff P j| ≤
          C * Real.exp (-((L : ℝ) ^ (m + 1) / 8)) := by
  filter_upwards [exists_abs_levelMoment_sub_zeroCouplingCoeff_le hsimple] with P ⟨C, hC, h⟩
  refine ⟨C, hC, fun n m hm j ↦ (h n m hm j).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact P.exp_neg_cellNum_div_le (Nat.succ_le_succ j.is_le)

/-- **The moments `β(F_m)` converge to `b_{n+1}`** along the chain, in the regime
([WL] `lem:infinite-volume`(iii)): the rate
`exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le` tends to `0`, and holds on the tori which
admit the step, which are eventually all (`Scales.eventually_admitsStep_torusChain`). -/
theorem tendsto_zeroCouplingMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      Tendsto (zeroCouplingMoment P n) atTop (𝓝 (zeroCouplingCoeff P n)) := by
  filter_upwards [exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le hsimple] with
    P ⟨C, _, h⟩ n
  exact P.tendsto_of_abs_sub_le_exp_neg_cellNum <|
    Scales.eventually_admitsStep_torusChain.mono fun m hm ↦ h n m hm

/-- **The limit `b_{n+1}` exists** ([WL] `lem:infinite-volume`(iii)), in the regime: the moments
`β(F_m)` converge along the chain (`tendsto_zeroCouplingMoment`). -/
theorem exists_tendsto_zeroCouplingMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ b : ℝ, Tendsto (zeroCouplingMoment P n) atTop (𝓝 b) :=
  (tendsto_zeroCouplingMoment hsimple).mono fun _ h n ↦ ⟨_, h n⟩

end CoreLean.WilsonLoop
