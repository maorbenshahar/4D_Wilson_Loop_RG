import CoreLean.WilsonLoop.Core.CurrentContinuity
import CoreLean.WilsonLoop.Core.LandauOperatorsTendsto
import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
import CoreLean.WilsonLoop.Core.LevelCurrents

/-!
# The inverses of the steps of the levels near the trivial configuration

Supplement `S-prop:current-terms`(a), (c), on the tori of the chain: at the level `j ≤ n` of the
torus `𝕋_m` of the chain for the step `n + 1`, the operators `G_1` and `H_1` of Core
`def:landau-operators`(iv) exist at the data of the level at every configuration near `1`.  The
data of the level at `U` are the pair `(U, J(U))` with the parameters of the level
(`levelUnitData_pair`), and along configurations `V i → 1` its inputs converge to those at `1`
(`eventually_inputsTendsto_levelUnitData_pair`): the configuration and the current are continuous
(`continuous_current`), and the averages `Q`, `Q'` and `𝖢^{(2)}` are continuous at `1`
(**sorried**).  At `U = 1` the current is `J(1) = 0`, so that the inverses are those of the
operators `Δ'_𝖺(1)`, `Q'G'²Q'^*`, `Δ_𝖺(1)` and `Q G(1) Q^*` (**sorried**: positive definite,
Supplement `S-prop:current-terms`(c), Core `thm:landau-operators`).  Then all the operators of
the pair converge, and the inverses exist near `1`
(`PairConcrete.Data.InputsTendsto.eventually_landauInvertible`).

## Main statements

* `Config.tendsto_nhds_iff`: a family of configurations converges iff its values do;
  `ZeroCouplingSetting.eventually_tendsto_chainLandauConfig`: `U(B) → 1` as `B → 0`.
* `ZeroCouplingSetting.levelUnitData_pair`, `ZeroCouplingSetting.levelUnitData_one_pair`: the
  pair of the level at `U`, and at `U = 1`.
* `ZeroCouplingSetting.eventually_inputsTendsto_levelUnitData_pair`: its inputs converge along
  `V i → 1`.
* `ZeroCouplingSetting.eventually_innerLandauInvertible_levelUnitData_one`,
  `ZeroCouplingSetting.eventually_landauInvertible_levelUnitData_one`: all the inverses exist at
  `U = 1`.
* `ZeroCouplingSetting.eventually_landauInvertible_levelUnitData_of_tendsto`: the inverses of
  Core `def:landau-operators`(iv) exist at the levels along every family of configurations
  converging to `1`;
  `ZeroCouplingSetting.eventually_landauInvertible_levelUnitData_chainLandauConfig`: **they exist
  at `U(B)`, for `B` near `0`.**

## Open items (sorried)

* `eventually_continuousAt_Qseq_levelUnitData_one`,
  `eventually_continuousAt_Qpseq_levelUnitData_one`,
  `eventually_continuousAt_C2_levelUnitData_one`: the averages `Q(U)`, `Q'(U)` and their quadratic
  parts `𝖢^{(2)}(U)` are continuous at `U = 1` (Core `prop:relative-average`(i),
  `lem:average-domain`(ii): holomorphic near `1`).
* `eventually_isUnit_ckern_DeltaP_levelUnitData_one`,
  `eventually_isUnit_ckern_Mop_levelUnitData_one`, `eventually_isUnit_ckern_DA_levelUnitData_one`,
  `eventually_isUnit_ckern_QGsQ_levelUnitData_one`:
  the compressed `Δ'_𝖺(1)`, `Q'G'(1)²Q'^*`, `Δ_𝖺(1)` and `Q G(1) Q^*` are invertible.

## References

* Supplement `S-prop:current-terms` (a), (c).
* Core `def:operators`, `def:landau-operators`, `thm:landau-operators`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices PairConcrete SequenceAverages SequenceOperators
  SequenceIndex CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The cast of configurations is continuous.** -/
theorem Config.continuous_cast {n n' : ℕ} (h : n = n') : Continuous (Config.cast (N := N) h) := by
  subst h
  exact continuous_id

omit [NeZero N] in
/-- **The cast of `1`-forms is continuous.** -/
theorem Form1.continuous_cast {n n' : ℕ} (h : n = n') : Continuous (Form1.cast (N := N) h) := by
  subst h
  exact continuous_id

omit [NeZero N] in
/-- **A family of configurations converges iff its values do**, as matrices: the invertible
matrices carry the topology of the matrices (`Matrix.isEmbedding_units_val`). -/
theorem Config.tendsto_nhds_iff {n : ℕ} {ι : Type*} {l : Filter ι} {V : ι → Config N n}
    {V₀ : Config N n} :
    Tendsto V l (𝓝 V₀) ↔ ∀ μ x, Tendsto (fun i ↦ ((V i μ x : GLN) : Mat)) l (𝓝 (V₀ μ x : Mat)) := by
  simp only [tendsto_pi_nhds, Matrix.isEmbedding_units_val.tendsto_nhds_iff, Function.comp_def]

namespace ZeroCouplingSetting

/-- **`U(B)` converges to `1` as `B → 0`**, in the regime, on every torus of the chain: it is `1`
at `B = 0` and real analytic there (`eventually_analyticAt_chainLandauConfig`). -/
theorem eventually_tendsto_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, Tendsto (P.chainLandauConfig n m) (𝓝 0) (𝓝 1) := by
  filter_upwards [eventually_analyticAt_chainLandauConfig] with P hA n m
  rw [← (hA n m).1, Config.tendsto_nhds_iff]
  exact fun σ w ↦ ((hA n m).2 σ w).continuousAt.tendsto

variable (P : ZeroCouplingSetting G L)

/-- **The pair of the level at `U`** (`torusUnitData`): the pair of the old sequence of the level
with the group mean of radius `r`, the logarithm, the configuration `U`, its current `J(U)` and
`𝖺 = 1`. -/
theorem levelUnitData_pair (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).pair =
      pairData (P.levelSeq n m j hj) P.r (U.cast (P.size_eq_N0_levelSeq n m j hj))
        (Form1.cast (P.size_eq_N0_levelSeq n m j hj)
          (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace U)) 1 :=
  rfl

/-- **The pair of the level at `U = 1`** is the pair `(1, 0)` with `𝖺 = 1`: the current of `1`
vanishes. -/
theorem levelUnitData_one_pair (n m j : ℕ) (hj : j ≤ n) :
    (P.levelUnitData n m j hj 1).pair = pairData (P.levelSeq n m j hj) P.r 1 0 1 := by
  rw [levelUnitData_pair, Config.cast_one, current_one, ← Form1.castₗ_apply, map_zero]

/-! ### The inputs of the pair near `U = 1` -/

/-- **The averages `Q(U)` of a level are continuous at `U = 1`** (Core `prop:relative-average`(i),
`lem:average-domain`(ii): near the trivial configuration the transports are holomorphic means and
the loops lie in the domain of the logarithm, so that `Q(U)` is holomorphic in `U`), in the regime,
on every torus of the chain which admits the step `n + 1`, at every level `j ≤ n`.  **Sorried.** -/
theorem eventually_continuousAt_Qseq_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) (A : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))),
        ContinuousAt (fun U ↦ Qseq (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU U A)
          1 := by
  sorry

/-- **The averages `Q'(U)` of the `0`-forms of a level are continuous at `U = 1`** (Core
`def:operators`(ii), `lem:average-domain`(ii)), in the regime, on every torus of the chain which
admits the step `n + 1`, at every level `j ≤ n`.  **Sorried.** -/
theorem eventually_continuousAt_Qpseq_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) (lam : Form0 N (SequenceAverages.N0 (P.levelSeq n m j hj))),
        ContinuousAt (fun U ↦ Qpseq (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU U lam)
          1 := by
  sorry

/-- **The quadratic parts `𝖢^{(2)}(U)` of the averages of a level are continuous at `U = 1`**
(Core `def:landau-operators`(iii) and the remark after it: `𝖢^{(2)}` is the second derivative at
`0` of the averages `B^{(j)}`, jointly holomorphic in the configuration and the form near `1`), in
the regime, on every torus of the chain which admits the step `n + 1`, at every level `j ≤ n`.
**Sorried.** -/
theorem eventually_continuousAt_C2_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) (A B : Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))),
        ContinuousAt (fun U ↦ C2 (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU U A B)
          1 := by
  sorry

/-- **The inputs of the pair of a level converge along configurations converging to `1`**
(`PairConcrete.Data.InputsTendsto`), in the regime, on every torus of the chain which admits the
step `n + 1`, at every level `j ≤ n`: the configuration and its current `J(U)` are continuous
(`continuous_current`), and the averages are continuous at `1`
(`eventually_continuousAt_Qseq_levelUnitData_one`,
`eventually_continuousAt_Qpseq_levelUnitData_one`,
`eventually_continuousAt_C2_levelUnitData_one`). -/
theorem eventually_inputsTendsto_levelUnitData_pair :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) {ι : Type*} {l : Filter ι} {V : ι → Config N (P.chainScales n m).size},
        Tendsto V l (𝓝 1) →
          (pairData (P.levelSeq n m j hj) P.r 1 0 1).InputsTendsto l
            (fun i ↦ (V i).cast (P.size_eq_N0_levelSeq n m j hj))
            (fun i ↦ Form1.cast (P.size_eq_N0_levelSeq n m j hj)
              (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace (V i))) := by
  filter_upwards [eventually_continuousAt_Qseq_levelUnitData_one,
    eventually_continuousAt_Qpseq_levelUnitData_one, eventually_continuousAt_C2_levelUnitData_one]
    with P hQ hQp hC n m hm j hj ι l V hV
  set e := P.size_eq_N0_levelSeq n m j hj
  have hW : Tendsto (fun i ↦ (V i).cast e) l (𝓝 1) :=
    ((Config.continuous_cast e).tendsto' 1 1 (Config.cast_one _)).comp hV
  have hJ : Tendsto (fun i ↦ Form1.cast e
      (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace (V i))) l (𝓝 0) := by
    refine (((Form1.continuous_cast e).comp (_root_.CoreLean.continuous_current _
      G.lieInput_of_compactSpace continuous_id)).tendsto' 1 0 ?_).comp hV
    rw [Function.comp_apply, id_eq, current_one, ← Form1.castₗ_apply, map_zero]
  exact ⟨hW, hJ, fun A ↦ (hQ n m hm j hj A).tendsto.comp hW,
    fun lam ↦ (hQp n m hm j hj lam).tendsto.comp hW,
    fun A B ↦ (hC n m hm j hj A B).tendsto.comp hW⟩

/-! ### The inverses at `U = 1` -/

/-! The four statements below are made for every sequence `S` equal to the sequence of the level,
rather than at `P.levelSeq n m j hj` itself: at that closed term the unifier checks the instances
of the forms of its lattice by evaluating its size, and does not terminate. -/

/-- **The compressed `Δ'_𝖺(1) = D^*D + Q'^*𝖺Q'` of a level is invertible** (Core
`def:operators`(ii), `thm:landau-operators`(i): `G'` exists; at `U = 1` the kernel of `D` consists
of the constants, which carry the mass of `Q'^*𝖺Q'`, the weights `𝖺_j` being positive), in the
regime, on every torus of the chain which admits the step `n + 1`, at every level `j ≤ n`.
**Sorried.** -/
theorem eventually_isUnit_ckern_DeltaP_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n), ∀ S : SeqDom, S = P.levelSeq n m j hj →
        IsUnit (ckern (piF0 G.lieInput_of_compactSpace Set.univ)
          (DeltaP S (Average.InBall P.r) Average.logU 1 1)) := by
  sorry

/-- **The compressed `Q'G'(1)²Q'^*` of a level is invertible** (Core `def:operators`(iii): the
inverse in `P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'`; `G'(1)` is positive definite and `Q'` is onto), in the
regime, on every torus of the chain which admits the step `n + 1`, at every level `j ≤ n`.
**Sorried.** -/
theorem eventually_isUnit_ckern_Mop_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n), ∀ S : SeqDom, S = P.levelSeq n m j hj →
        IsUnit (ckern (piFun G.lieInput_of_compactSpace (BPt S))
          (Mop (Gp S G.lieInput_of_compactSpace (Average.InBall P.r) Average.logU 1 1 Set.univ)
            (Qpseq S (Average.InBall P.r) Average.logU 1)
            (QpseqStar S (Average.InBall P.r) Average.logU 1))) := by
  sorry

/-- **The compressed `Δ_𝖺(1) = 𝐇(1) + DRD^* + Q^*𝖺Q` of a level is invertible** (Supplement
`S-prop:current-terms`(c): "`G(1)⁻¹` positive"; Core `thm:landau-operators`(iv): positive definite
on the torus, the constants carrying the mass of `Q^*Q`), in the regime, on every torus of the
chain which admits the step `n + 1`, at every level `j ≤ n`.  At the current `0` the operator
`Δ_𝖺` of the pair is `DA` (`PairConcrete.DA`). **Sorried.** -/
theorem eventually_isUnit_ckern_DA_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n), ∀ S : SeqDom, S = P.levelSeq n m j hj →
        IsUnit (ckern (piF1 G.lieInput_of_compactSpace Set.univ)
          (DA S G.lieInput_of_compactSpace (pairData S P.r 1 0 1))) := by
  sorry

/-- **The compressed `Q G(1) Q^*` of a level is invertible** (Supplement `S-prop:current-terms`(c),
Core `thm:landau-operators`(iv): `G(1)` is positive definite and `Q` is onto), in the regime, on
every torus of the chain which admits the step `n + 1`, at every level `j ≤ n`.  **Sorried.** -/
theorem eventually_isUnit_ckern_QGsQ_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n), ∀ S : SeqDom, S = P.levelSeq n m j hj →
        IsUnit (ckern (piFun G.lieInput_of_compactSpace (LBond S))
          (Qseq S (Average.InBall P.r) Average.logU 1 ∘ₗ
            Gs S G.lieInput_of_compactSpace (Average.InBall P.r) Average.logU 1 1 Set.univ
              (aC_ne S) ∘ₗ
            QseqStar S (Average.InBall P.r) Average.logU 1)) := by
  sorry

/-- **At `U = 1` the inner inverses of Core `def:landau-operators` exist at every level**
(`PairConcrete.Data.InnerLandauInvertible`), in the regime, on every torus of the chain which
admits the step `n + 1`: the current is `J(1) = 0`, so that they are the inverses of `Δ'_𝖺(1)`,
`Q'G'(1)²Q'^*`, `Δ_𝖺(1)` and `Q G(1) Q^*` (`Data.innerLandauInvertible_of_J_eq_zero`). -/
theorem eventually_innerLandauInvertible_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n),
        (P.levelUnitData n m j hj 1).pair.InnerLandauInvertible G.lieInput_of_compactSpace := by
  filter_upwards [eventually_isUnit_ckern_DeltaP_levelUnitData_one,
    eventually_isUnit_ckern_Mop_levelUnitData_one, eventually_isUnit_ckern_DA_levelUnitData_one,
    eventually_isUnit_ckern_QGsQ_levelUnitData_one] with P h₁ h₂ h₃ h₄ n m hm j hj
  rw [levelUnitData_one_pair]
  exact Data.innerLandauInvertible_of_J_eq_zero rfl (h₁ n m hm j hj _ rfl) (h₂ n m hm j hj _ rfl)
    (h₃ n m hm j hj _ rfl) (h₄ n m hm j hj _ rfl)

/-- **At `U = 1` the inverses of Core `def:landau-operators`(iv) exist at every level**
(`PairConcrete.Data.LandauInvertible`), in the regime, on every torus of the chain which admits the
step `n + 1`: the current is `J(1) = 0`, so that they are the inverses of `Δ_𝖺(1)` and
`Q G(1) Q^*` (`Data.landauInvertible_of_J_eq_zero`). -/
theorem eventually_landauInvertible_levelUnitData_one :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n),
        (P.levelUnitData n m j hj 1).pair.LandauInvertible G.lieInput_of_compactSpace := by
  filter_upwards [eventually_isUnit_ckern_DA_levelUnitData_one,
    eventually_isUnit_ckern_QGsQ_levelUnitData_one] with P h₃ h₄ n m hm j hj
  rw [levelUnitData_one_pair]
  exact Data.landauInvertible_of_J_eq_zero rfl (h₃ n m hm j hj _ rfl) (h₄ n m hm j hj _ rfl)

/-! ### Near `U = 1` -/

/-- **The inverses of Core `def:landau-operators`(iv) exist at the levels along every family of
configurations converging to `1`** (Supplement `S-prop:current-terms`(a), (c)), in the regime, on
every torus of the chain which admits the step `n + 1`, at every level `j ≤ n`: the inputs of the
pairs converge (`eventually_inputsTendsto_levelUnitData_pair`), all the inverses exist at `1`
(`eventually_innerLandauInvertible_levelUnitData_one`,
`eventually_landauInvertible_levelUnitData_one`), so that the operators converge and stay
invertible (`PairConcrete.Data.InputsTendsto.eventually_landauInvertible`). -/
theorem eventually_landauInvertible_levelUnitData_of_tendsto :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) {ι : Type*} {l : Filter ι} {V : ι → Config N (P.chainScales n m).size},
        Tendsto V l (𝓝 1) →
          ∀ᶠ i in l, (P.levelUnitData n m j hj (V i)).pair.LandauInvertible
            G.lieInput_of_compactSpace := by
  filter_upwards [eventually_inputsTendsto_levelUnitData_pair,
    eventually_innerLandauInvertible_levelUnitData_one,
    eventually_landauInvertible_levelUnitData_one] with P hI hin hout n m hm j hj ι l V hV
  have hin' := hin n m hm j hj
  have hout' := hout n m hm j hj
  rw [levelUnitData_one_pair] at hin' hout'
  filter_upwards [(hI n m hm j hj hV).eventually_landauInvertible _ hin' hout'] with i hi
  rw [levelUnitData_pair]
  exact hi

/-- **The inverses of Core `def:landau-operators`(iv) exist at the levels at `U(B)`, for `B` near
`0`** (Supplement `S-prop:current-terms`(a): "at a gauge field `G_1` is symmetric and positive
definite", Core `thm:landau-operators`(iv); (c): at `(1, 0)` the form is "`G(1)⁻¹`", positive):
in the regime, on every torus of the chain which admits the step `n + 1`, at every level
`i ≤ n`, the compressed `G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` and `Q G_1 Q^*` of the data of the level at
`U(B)` are invertible (`PairConcrete.Data.LandauInvertible`), for `B` near `0`.

At `B = 0` the configuration is `1` and the current `J(1) = 0`, so that `G_1⁻¹` is
`Δ_𝖺(1) = G(1)⁻¹ = 𝐇(1) + DRD^* + Q^*Q`, positive definite on the torus (the constants carry the
mass of `Q^*Q`), and `Q G(1) Q^*` is positive definite since `Q` is onto.  The inner inverses of
upstream's operators exist there as well: the data have `Ω_D` the whole torus and `𝖺 = 1`, and
`G' = (D^*D + Q'^* 𝖺 Q')⁻¹` (`Gp`, `constraintOp0`, with the weights `𝖺_j > 0`) is positive
definite, the constants carrying the mass of `Q'^* 𝖺 Q'`; then `R`, `G_π = G(1)` and its `H`
exist (`eventually_innerLandauInvertible_levelUnitData_one`,
`eventually_landauInvertible_levelUnitData_one`).  All the operators are built from `U(B)` and
`J(U(B))`, continuous in `B`, by compositions and inverses which are units at `B = 0`, so they are
continuous at `B = 0` and stay invertible near it
(`eventually_landauInvertible_levelUnitData_of_tendsto`, along `U(B) → 1`,
`eventually_tendsto_chainLandauConfig`).  Core `thm:landau-operators` is stated on Dirichlet
domains; on the torus of the chain the argument is the one above. -/
theorem eventually_landauInvertible_levelUnitData_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ i : Fin (n + 1),
        ∀ᶠ B in 𝓝 0, (P.levelUnitData n m i i.is_le
          (P.chainLandauConfig n m B)).pair.LandauInvertible G.lieInput_of_compactSpace := by
  filter_upwards [eventually_tendsto_chainLandauConfig,
    eventually_landauInvertible_levelUnitData_of_tendsto] with P hU hL n m hm i
  exact hL n m hm i i.is_le (hU n m)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
