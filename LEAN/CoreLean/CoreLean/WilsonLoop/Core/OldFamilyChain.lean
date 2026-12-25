module

public import CoreLean.WilsonLoop.Core.LevelFamilyIdentity
public import CoreLean.WilsonLoop.Core.RegularTermsAdd
public import CoreLean.WilsonLoop.Core.RegularTermsChangeLevel

/-!
# The old families of a step along the chain of tori

The potentials of the step `j + 1` contain the whole families `𝐄^{(i+1)}`, `i < j`, of the earlier
steps (Core `def:old-terms`, `eq:step-family`).  The induction on the levels gives them in two
parts, the family of order zero (`HasNormalisationFamilyChainOn`) and the family of the fluctuation
integral (`HasFluctFamilyChainOn`), each in the pair setting of its own level.  This file chooses
the old families of a step once: for every `i < j` the sums of the two parts on the tori
`𝕋_m, 𝕋_{m+1}, …`, as families of regular terms of the order `i + 1` in the pair settings of the
level `j + 1`, with all that the step reads of them (`IsOldFamilyChain`).

## Main definitions

* `ZeroCouplingSetting.IsStepFamilyOn`: a family of terms gives the whole step functional of a
  level on a set of configurations: `exp (Σ_z 𝐄(U, z) - log Z^{(j)}(U))` is the fluctuation
  integral up to a constant.
* `ZeroCouplingSetting.HasStepFamilyChainOn`: such families of regular terms along the chain.
* `ZeroCouplingSetting.IsOldFamilyChain`: the old families of a step along the chain.

## Main statements

* `ZeroCouplingSetting.HasNormalisationFamilyChainOn.hasStepFamilyChainOn`: the sums of the families
  of order zero and of the fluctuation integral, on the regular minimal configurations of a level,
  are families of regular terms which give the step functional there and near `B = 0`.
* `ZeroCouplingSetting.exists_isOldFamilyChain`: **the old families of a step exist** for small
  radii `α₀`, `α₁`, with the bound `2 E₀`.
* `ZeroCouplingSetting.IsStepFamilyOn.exp_levelTotal_sub`: the differences of the totals of an old
  family are those of the step functional at the averages, in the exponential.

## Implementation notes

* **One choice of the witnesses.**  The hypotheses of the induction are existence statements, one
  for each level and part.  The identities, the agreement of the tori, the covariance and the
  reference coefficients have to be read for the same terms, so they are the fields of one structure
  on given families, and `exists_isOldFamilyChain` is the only place where the families are chosen.
* The covariance of the sum of the family of order zero is not among the hypotheses. It follows from
  the identity with `Z^{(j)}` (`IsNormalisationFamily.sumCovariant`), which is read near the trivial
  configuration only. So no condition on the regular constant `ρ` is needed.
* The families of a level are families of the later level by the equality of the pair spaces at
  small radii (`exists_pairSpace₂_levelPairSetting_eq`); the functions on the pairs are the same.

## References

* Core `def:old-terms`, `eq:step-family`, `def:regular-terms`, `eq:small-domain-agreement`,
  `eq:step-torus-identity`, `thm:small-field-step`.
* [WL] `lem:infinite-volume`(ii), `eq:beta-split`, `lem:zero-coupling-family`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge GaugeGroup Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The whole family of a level on a set -/

section OnSet

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} {hj : j ≤ n}

/-- The total `Σ_z 𝐄(U, z)` over the points of a level is additive in the family of terms. -/
theorem levelTotal_add (E E' : TermFamily (N := N) (P.levelSeqDom n m j hj))
    (U : Config N (P.chainScales n m).size) :
    P.levelTotal n m j hj (E + E') U = P.levelTotal n m j hj E U + P.levelTotal n m j hj E' U := by
  have hj' : j + 1 ≤ (P.levelSeqDom n m j hj).k := Nat.succ_le_succ hj
  simp only [levelTotal, regularSumAt_add hj',
    finsum_mem_add_distrib ((P.levelSeqDom n m j hj).finite_TL hj')]

/-- **A family of terms gives the step functional of a level on a set `𝒰` of configurations** (Core
`eq:step-torus-identity` for the whole family `𝐄^{(j+1)}` of `eq:step-family`):
`exp (Σ_z 𝐄(U, z) - log Z^{(j)}(U)) = c ∫ χ^{(j)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_C(A)` for `U ∈ 𝒰`, the
integral at the averages `M^{j+1} U` (`levelFluctIntegral`), with one constant `c`.  So the total is
a logarithm of `Z^{(j)}` times the integral, up to a constant. -/
def IsStepFamilyOn (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) {n m j : ℕ}
    {hj : j ≤ n} (𝒰 : Set (GField G (P.chainScales n m).size))
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj)) (c : ℂ) : Prop :=
  ∀ U ∈ 𝒰, Complex.exp
      (P.levelTotal n m j hj E U.toConfig - Real.log (P.levelNormalisation n m j hj U.toConfig)) =
    c * P.levelFluctIntegral g β χ n m j hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U)

/-- **The sum of the two parts gives the step functional** ([WL] `eq:beta-split`): a family which
gives the normalisation on a set and one which gives the fluctuation integral there have a sum which
gives the step functional there. -/
theorem IsNormalisationFamilyOn.isStepFamilyOn_add {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
    {𝒰 : Set (GField G (P.chainScales n m).size)}
    {E E' : TermFamily (N := N) (P.levelSeqDom n m j hj)} {const c : ℂ}
    (h : P.IsNormalisationFamilyOn 𝒰 E const) (h' : P.IsFluctFamilyOn g β χ 𝒰 E' c) :
    P.IsStepFamilyOn g β χ 𝒰 (E + E') (Complex.exp (-const) * c) := by
  intro U hU
  rw [levelTotal_add, h U hU, mul_assoc, ← h' U hU, ← Complex.exp_add]
  ring_nf

/-- **The constant of an old family cancels in the differences** (Core `def:old-terms`,
`eq:localised-action`): if a family gives the step functional on the regular minimal configurations
of the level, then for two of them at which the fluctuation integral is positive the exponential of
the difference of the totals is that of the values of the step functional at their averages
(`torusLevelFunctional`), the terms which the old action reads (`torusOldAction_succ`). -/
theorem IsStepFamilyOn.exp_levelTotal_sub {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {ρ : ℝ}
    {E : TermFamily (N := N) (P.levelSeqDom n m j hj)} {c : ℂ}
    (h : P.IsStepFamilyOn g β χ (P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj)) E c)
    {U U' : GField G (P.chainScales n m).size}
    (hU : U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj))
    (hU' : U' ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj))
    (hI : 0 < P.levelFluctIntegral g β χ n m j hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U))
    (hI' : 0 < P.levelFluctIntegral g β χ n m j hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U')) :
    Complex.exp (P.levelTotal n m j hj E U.toConfig - P.levelTotal n m j hj E U'.toConfig) =
      Real.exp
        (torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g β χ
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U) -
          torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g β χ
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U')) := by
  -- at a configuration of the set the step functional of its averages is `log Z + log I`
  have key {V : GField G (P.chainScales n m).size}
      (hV : V ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj)) :
      torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g β χ
          (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) V) =
        Real.log (P.levelNormalisation n m j hj V.toConfig) +
          Real.log (P.levelFluctIntegral g β χ n m j hj
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) V)) :=
    congrArg (fun W : GField G (P.chainScales n m).size ↦
      Real.log (P.levelNormalisation n m j hj W.toConfig) + _) hV.1
  have hc : c ≠ 0 := left_ne_zero_of_mul (h U hU ▸ Complex.exp_ne_zero _)
  have hdiv := congrArg₂ (· / ·) (h U hU) (h U' hU')
  simp only [← Complex.exp_sub] at hdiv
  rw [mul_div_mul_left _ _ hc] at hdiv
  rw [key hU, key hU', show ∀ a b a' b' : ℝ, a + b - (a' + b') = (a - a') + (b - b') by
    intros; ring, Real.exp_add, Real.exp_sub (Real.log _) (Real.log (P.levelFluctIntegral ..)),
    Real.exp_log hI, Real.exp_log hI', Complex.ofReal_mul, Complex.ofReal_div, ← hdiv,
    Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  ring_nf

end OnSet

/-- **The step functional of a level is given on sets `𝒰_m` of configurations by families of regular
terms along the chain** (Core `thm:small-field-step`(i)–(iii) for the whole family `𝐄^{(j+1)}`,
[WL] `lem:infinite-volume`(ii)): `HasLocalFamilyChain` with the covariance of the sum, the identity
`IsStepFamilyOn` on the set `𝒰_m` of each torus `𝕋_m`, and the identity `IsFamilyOf` with the step
functional near `B = 0`, in which there is one logarithm. -/
def HasStepFamilyChainOn (P : ZeroCouplingSetting G L) (K : RegularFamilyNumbers G L)
    (α : RegularFamilyConstants) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) {n : ℕ} (j : Fin (n + 1))
    (𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)) : Prop :=
  P.HasLocalFamilyChain K α j fun m Q E ↦ SumCovariant Q (j + 1) α.α₀ α.α₁ E ∧
    (∃ c, P.IsStepFamilyOn g β χ (𝒰 m) E c) ∧
      ∃ const, IsFamilyOf (P.levelStepFunctional g β χ n m j) E const

/-- **The sums of the two parts are the whole families of a level** ([WL] `eq:beta-split`, Core
`eq:step-family`): if the normalisations and the fluctuation integrals of a level are given on its
regular minimal configurations by families along the chain, with the numbers `K` and the constants
`α`, `α'`, then the sums `𝐄_0 + 𝐄_fl` of these families give its step functional there, with the
constants `α.add α'`.  The pairs of the configurations of the set at some regular constant are
assumed to lie in the pair spaces
(`eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel`); the covariance of the sum
`𝐄_0` follows (`IsNormalisationFamily.sumCovariant`). -/
theorem HasNormalisationFamilyChainOn.hasStepFamilyChainOn [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α α' : RegularFamilyConstants}
    {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {j : Fin (n + 1)} (hL : Odd L) {ρ ρ₀ : ℝ} (hρ : 0 < ρ)
    (hρ₀ : 0 < ρ₀)
    (hpair : ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ), ∀ U ∈ P.regularLevelSets ρ₀ j m, ∀ X,
      IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
        currentPair (P.levelSeqDom n m j j.is_le) G.lieInput_of_compactSpace X
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom j.is_le)) ∈
            pairSpace₂ (P.levelPairSetting K.A hM n m j j.is_le) (j + 1) X α.α₀ α.α₁)
    (h : P.HasNormalisationFamilyChainOn K α j (P.regularLevelSets ρ j))
    (h' : P.HasFluctFamilyChainOn K α' g β χ j (P.regularLevelSets ρ j)) :
    P.HasStepFamilyChainOn K (α.add α') g β χ j (P.regularLevelSets ρ j) := by
  refine h.add h' fun hM m T T' ⟨const, hT⟩ ⟨hcov, c, hT'⟩ ↦ ?_
  have hMc := K.A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM
  have hm := P.admitsStep_chainScales n m
  -- the family of order zero at the small minimal configurations
  have hN : IsNormalisationFamily (P.levelPairSetting K.A hM n m j j.is_le) T.E const :=
    (hT.mono (regularLevelSets_mono (min_le_left ρ ρ₀) j m)).isNormalisationFamily
      (R₀ := refSeqDom L hL K.A.three_le_L) rfl K.isAdmissible.good (.refl _) K.isAdmissible.ϱ_le
      hMc (lt_min hρ hρ₀) fun U hU ↦ hpair hM m U (regularLevelSets_mono (min_le_right ρ ρ₀) j m hU)
  have hcov₀ : SumCovariant (P.levelPairSetting K.A hM n m j j.is_le) (j + 1) α.α₀ α.α₁ T.E :=
    hN.sumCovariant (R₀ := refSeqDom L hL K.A.three_le_L) rfl K.isAdmissible.good hm (.refl _)
      K.isAdmissible.ϱ_le hMc
  have hlevel : IsFamilyOf (P.levelFunction n m j) T.E const :=
    IsNormalisationFamily.isLevelFamily (T := T.toRegularTerms hcov₀)
      (R₀ := refSeqDom L hL K.A.three_le_L) hN rfl K.isAdmissible.good hm (.refl _)
      K.isAdmissible.ϱ_le hMc
  obtain ⟨const', hfl⟩ := IsFluctFamilyOn.exists_isFamilyOf (T := T'.toRegularTerms hcov) hL
    K.isAdmissible hM hρ α'.α₀_pos α'.α₁_pos hT'
  exact ⟨(hcov₀.mono (min_le_left _ _) (min_le_left _ _)).add
      (hcov.mono (min_le_right _ _) (min_le_right _ _)),
    ⟨_, hT.isStepFamilyOn_add hT'⟩, const + const',
    P.levelStepFunctional_eq_add g β χ n m j ▸ hlevel.add hfl⟩

/-- The families of a level which give its step functional are such families with smaller radii
`α₀`, `α₁` and a larger bound `E₀`. -/
theorem HasStepFamilyChainOn.mono {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L}
    {α α' : RegularFamilyConstants} {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {j : Fin (n + 1)}
    {𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)}
    (h : P.HasStepFamilyChainOn K α g β χ j 𝒰) (h₀ : α'.α₀ ≤ α.α₀) (h₁ : α'.α₁ ≤ α.α₁)
    (hE : α.E₀ ≤ α'.E₀) : P.HasStepFamilyChainOn K α' g β χ j 𝒰 :=
  HasLocalFamilyChain.mono (h.imp fun _ _ _ ⟨hcov, hT⟩ ↦ ⟨hcov.mono h₀ h₁, hT⟩) h₀ h₁ hE

/-- **The families of a level in the pair settings of another level** (Core `def:old-terms`): if the
pair spaces of the order `i + 1` are the same for the levels `i + 1` and `j + 1`
(`exists_pairSpace₂_levelPairSetting_eq`), then the families along the chain which give the step
functional of the level `i + 1` are, with the same functions on the pairs, families of regular terms
of the order `i + 1` in the pair settings of the level `j + 1`, which agree on the small domains. -/
theorem HasStepFamilyChainOn.exists_changeLevel
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants}
    {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {i : Fin (n + 1)} {j : ℕ} (hj : j ≤ n)
    {𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)} (hM : K.A.blockThreshold ≤ L ^ P.e)
    (hX : ∀ (m : ℕ) (X : Set (Tor (ellT L (P.e + m + 1)))),
      pairSpace₂ (P.levelPairSetting K.A hM n m i i.is_le) (i + 1) X α.α₀ α.α₁ =
        pairSpace₂ (P.levelPairSetting K.A hM n m j hj) (i + 1) X α.α₀ α.α₁)
    (h : P.HasStepFamilyChainOn K α g β χ i 𝒰) (m : ℕ) :
    ∃ T : ∀ l : ℕ, RegularTerms (P.levelPairSetting K.A hM n (m + l) j hj) (i + 1)
        α.α₀ α.α₁ α.E₀ K.κ,
      (∀ l, ∃ c, P.IsStepFamilyOn g β χ (j := i) (hj := i.is_le) (𝒰 (m + l)) (T l).E c) ∧
      (∀ l, ∃ const, IsFamilyOf (j := i) (P.levelStepFunctional g β χ n (m + l) i) (T l).E const) ∧
      ∀ l, AgreeOnSmallDomains (P.isCover_levelSeqDom n (m + l) j hj)
        (P.levelPairSetting K.A hM n (m + l) j hj) (P.levelPairSetting K.A hM n (m + (l + 1)) j hj)
        (i + 1) α.α₀ α.α₁ (T l).E (T (l + 1)).E := by
  obtain ⟨T, hT, hag⟩ := h hM m
  have hT' (l : ℕ) := DomainSeq.exists_regularTerms_of_pairSpace₂_eq
    (D := P.levelTorus n (m + l) i i.is_le) (D' := P.levelTorus n (m + l) j hj) (hX (m + l))
    ((T l).toRegularTerms (hT l).1)
  choose T' hTE using hT'
  refine ⟨T', fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · rw [hTE]
    exact (hT l).2.1
  · rw [hTE]
    exact (hT l).2.2
  · rw [hTE, hTE]
    exact AgreeOnSmallDomains.changeSeq (D₁ := P.levelTorus n (m + l) i i.is_le)
      (D₂ := P.levelTorus n (m + l) j hj) (D₁' := P.levelTorus n (m + (l + 1)) i i.is_le)
      (D₂' := P.levelTorus n (m + (l + 1)) j hj) (hag l) (P.isCover_levelSeqDom n (m + l) j hj)
      (hX (m + l)) (hX (m + (l + 1)))

/-! ### The old families of a step -/

/-- **The old families of the step `j + 1` along the chain** (Core `def:old-terms`; [WL]
`lem:infinite-volume`(ii)), on the tori `𝕋_m, 𝕋_{m+1}, …` of the chain for the step `n + 1`:
families `T i l` of regular terms of the orders `i + 1 ≤ j` on `𝕋_{m+l}`, in the pair settings of
the level `j + 1`, with the properties which the step reads.  The clauses of `def:regular-terms`,
among them the covariance of the sum, are in the type of `T`. -/
structure IsOldFamilyChain {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L}
    {hM : K.A.blockThreshold ≤ L ^ P.e} {n m : ℕ} {j : Fin (n + 1)} {α₀ α₁ E₀ : ℝ} (ρ : ℝ)
    (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
    (T : ∀ (i : Fin j) (l : ℕ),
      RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ) :
    Prop where
  /-- On the regular minimal configurations of the level `i + 1` the total of the family is a
  logarithm of the normalisation times the fluctuation integral of the level, up to a constant.  It
  is read by the identity of the potentials with the exponent of the fluctuation integral
  (`torusExponent_eq`, through `IsStepFamilyOn.exp_levelTotal_sub`). -/
  isStepFamilyOn : ∀ (i : Fin j) (l : ℕ), ∃ c, P.IsStepFamilyOn g β χ (j := i)
    (hj := i.is_lt.le.trans j.is_le) (P.regularLevelSets ρ (i.castLE j.isLt.le) (m + l))
    (T i l).E c
  /-- Near `B = 0` the total is the step functional of the level `i + 1`, up to a constant.  It is
  read by the reference coefficients of the families (`def:reference-coefficient`,
  `exists_isRefCoefficient_isOldFamilyChain`). -/
  isFamilyOf : ∀ (i : Fin j) (l : ℕ), ∃ const, IsFamilyOf (j := i.castLE j.isLt.le)
    (P.levelStepFunctional g β χ n (m + l) (i.castLE j.isLt.le)) (T i l).E const
  /-- The families of consecutive tori agree on the small domains.  It is read by the reference
  coefficients, and by the transport of the potentials between the tori
  (`prop:activity-locality`). -/
  agree : ∀ (i : Fin j) (l : ℕ), AgreeOnSmallDomains (P.isCover_levelSeqDom n (m + l) j j.is_le)
    (P.levelPairSetting K.A hM n (m + l) j j.is_le)
    (P.levelPairSetting K.A hM n (m + (l + 1)) j j.is_le) (i + 1) α₀ α₁ (T i l).E (T i (l + 1)).E

/-- **The old families of a step exist** (Core `def:old-terms` in `thm:small-field-step`): for the
numbers `K` there is a constant `c > 0` such that in the regime, for all constants `α` with
`M (α₀ + α₁) ≤ c` and every regular constant `ρ > 0`, the following holds at every level `j + 1` of
every step.  If the normalisations and the fluctuation integrals of the levels `i + 1 < j + 1` are
given on their regular minimal configurations by families along the chain with the numbers `K` and
the constants `α`, then on the tori from any `𝕋_m` on there are old families of the step `j + 1`
(`IsOldFamilyChain`) with the constants `α₀, α₁` and the bound `2 E₀`: the sums of the given
families. -/
theorem exists_isOldFamilyChain [ConnectedSpace G.carrier] (hL : Odd L) (h28 : 28 ≤ L)
    (K : RegularFamilyNumbers G L) :
    ∃ c > (0 : ℝ), ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ α : RegularFamilyConstants,
      (L : ℝ) ^ P.e * (α.α₀ + α.α₁) ≤ c → ∀ ρ > (0 : ℝ), ∀ {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ}
        {j : Fin (n + 1)},
        (∀ i < j, P.HasNormalisationFamilyChainOn K α i (P.regularLevelSets ρ i)) →
        (∀ i < j, P.HasFluctFamilyChainOn K α g β χ i (P.regularLevelSets ρ i)) →
          ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ),
            ∃ T : ∀ (i : Fin j) (l : ℕ),
              RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1)
                α.α₀ α.α₁ (2 * α.E₀) K.κ,
              IsOldFamilyChain ρ g β χ T := by
  obtain ⟨c, hc, hspace⟩ := exists_pairSpace₂_levelPairSetting_eq (G := G) K hL h28
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel hL
    K.isAdmissible] with P hpair α hα ρ hρ g β χ n j h₀ hfl hM m
  obtain ⟨ρ₀, hρ₀, hpair⟩ := hpair hM _ α.α₀_pos
  -- the whole families of each level, with the constants `α₀, α₁, 2 E₀`
  have hS (i : Fin (n + 1)) (hi : i < j) :=
    ((h₀ i hi).hasStepFamilyChainOn hL hρ hρ₀
      (fun _ m U hU X _ ↦ hpair n m i i.is_le U hU α.α₁ α.α₁_pos X) (hfl i hi)).mono
        (α' := ⟨α.α₀, α.α₁, 2 * α.E₀, α.α₀_pos, α.α₁_pos, mul_pos two_pos α.E₀_pos⟩)
        (min_self α.α₀).ge (min_self α.α₁).ge (two_mul α.E₀).ge
  -- in the settings of the level `j + 1`
  have hS' (i : Fin (n + 1)) (hi : i < j) := HasStepFamilyChainOn.exists_changeLevel
    (α := ⟨α.α₀, α.α₁, 2 * α.E₀, α.α₀_pos, α.α₁_pos, mul_pos two_pos α.E₀_pos⟩) j.is_le hM
    (fun m ↦ hspace P hM α.α₀ α.α₁ α.α₀_pos α.α₁_pos hα n m i j i.is_le j.is_le) (hS i hi) m
  choose T hT hT' hag using fun i : Fin j ↦ hS' (i.castLE j.isLt.le) i.is_lt
  exact ⟨T, hT, hT', hag⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
