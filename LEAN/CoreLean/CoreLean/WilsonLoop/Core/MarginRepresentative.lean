module

public import CoreLean.WilsonLoop.Core.SelfRepresentative
public import CoreLean.WilsonLoop.Core.RegionClassRead
public import CoreLean.WilsonLoop.Core.TrivialPairMembership
public import CoreLean.WilsonLoop.Core.JoinedDefined
public import CoreLean.RetainedLandauBox

/-!
# The pairs of the constructions on an interior domain lie in the sets of the second family

Core `cor:sets-second-family`: a pair of `𝔈_j(X; ρ)` on an interior domain is a root of the third
form of `𝔈°_j(X; ρ̄)` and a representative of `𝔘^c_j(X; α₀, α₁)`, so a pair of `𝔓_j(X)`.  The
gauge field of the pair has to be regular on a margin of `X` (`lem:gauge-margin`), and the numbers
satisfy the conditions of `lem:sets-in-spaces`.

## Main statements

* `exists_margin_rep`: `lem:sets-in-spaces` for one pair: a pair `(e^{ia₀A'}U, 𝐉)` over a gauge
  field which is regular on a margin has the representative `(U, A')`, for every sequence of
  domains.  For `A' = 0` and the current of `U` this is `exists_currentPair_rep`.
* `exists_explicit_rep`: the same for a pair with the explicit conditions on an interior domain.
* `exists_joined_mem_derivedOver`: **`cor:sets-second-family`** for the pairs which are joined to
  real pairs.
* `exists_quint_mem_derivedOver`: the pairs of the coordinates of `lem:trivial-coordinates`(i) lie
  in `𝔓_j(X)`, with the gauge field `1`.

## References

Core `lem:gauge-margin`, `lem:sets-in-spaces`, `lem:regular-membership`, `cor:sets-second-family`,
`def:derived-terms`, `lem:trivial-coordinates`(i).
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational
  PairConcrete LatticePaths SpaceStability MovedPlaquette RetainedSmallField SequenceIndex
  WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

/-- **`lem:sets-in-spaces` for one pair** (Core, with `lem:regular-membership`): there are numbers
`c₅`, `c_dl`, `C_rm`, `c > 0`, which depend on `G`, `L` and the constants of the derived
configurations only, such that a pair `(e^{ia₀A'}U, 𝐉)` on `X` whose gauge field `U` is regular on a
margin of `X` with the constant `t`, whose form has numbers of at most `n'` and whose second entry
has the size `α₀`, all in the unit `a_j`, lies in `𝔘^c_j(X; α₀, α₁)` with the representative
`(U, A')`.  The sequence of domains is arbitrary. -/
theorem exists_margin_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ}
    (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm c : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM →
      S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {X : Set (Tor (ellT S.L S.mT))} {t n' α₀ α₁ : ℝ}, 0 < t → 0 < n' →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + n') ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → n' ≤ 1 / 512 → Crm * (t + n') ≤ α₀ → n' ≤ α₁ →
      (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ {U : Config N (SequenceAverages.N0 S)},
      HasMargin hG S j X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) t U →
    ∀ (q : RetainedSmallField.PairOn (N := N) S X) (A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ),
      (∀ b, A' b ∈ G.lieC) → sp S.L S.k j * sup1On S X (formValue S X A') ≤ n' →
      sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X)
        (restrictSupport S (fineSet S X) U)) (formValue S X A') ≤ n' →
      (∀ b, q.2 b ∈ G.lieC) →
      IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X)
        (restrictSupport S (fineSet S X) U)) j α₀ (formValue S X q.2) →
      (∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b.val.1 b.val.2) →
      PairSpaceRep Q j X α₀ α₁ α₀ q (restrictSupport S (fineSet S X) U) A' := by
  obtain ⟨c₅, cdl, Crm, _, hc₅, hcdl, hCrm, -, hreg⟩ :=
    regular_membership G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  obtain ⟨c, hc, hag⟩ := exists_agreeAt G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc, ?_⟩
  intro S Q hSL hSame hϱ hmc hm₁ hRM j hj X t n' α₀ α₁ ht hn' n1 n2 n3 n4 n5 n6 n7 n8 U hmar q A'
    hA hA₁ hA₂ hq hqs hqU
  have hα₀ : 0 ≤ α₀ := (mul_pos hCrm (add_pos ht hn')).le.trans n5
  -- the sequence with the whole torus up to the scale `j` and empty domains above
  have h4 : ∀ i, 1 ≤ i → i < S.k → ((fullSeq S j hj).Ω i)ᶜ.Nonempty →
      ((fullSeq S j hj).Ω (i + 1)).Nonempty → ((27 * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i <
        setDist ((fullSeq S j hj).Ω i)ᶜ ((fullSeq S j hj).Ω (i + 1)) := fun i _ _ h h' ↦ by
    change ((if i ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT)))ᶜ).Nonempty at h
    change (if i + 1 ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT))).Nonempty at h'
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, compl_univ] at h
      exact absurd h not_nonempty_empty
    · rw [ite_eq_right (by omega)] at h'
      exact absurd h' not_nonempty_empty
  refine (hag S Q hSL hSame hϱ hmc 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero
    (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4 hj n7 n8 hα₀
    (hn'.trans_le n6) le_rfl le_rfl X _ _ _).2 ?_
  obtain ⟨V, v1, v2, v3, v4⟩ := hmar
  have hmcM : Q.mc ≤ S.mM := by
    refine (Nat.pow_le_pow_iff_right (show 1 < S.L by omega)).1 (le_trans ?_ hmc)
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact (hreg (setDomains S 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero
      (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4)
    (PairSetting.changeDomains (S := S) 27 (by norm_num) (fullSeq S j hj).Ω
      (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top
      (fullSeq S j hj).cubes h4 Q) hSL hSame hϱ (le_refl 27) hmcM hmc hm₁ hRM hj X
    (fun z _ ↦ by
      change z ∈ (if j ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT)))
      rw [ite_eq_left le_rfl]
      exact mem_univ z) (γ₀ := α₀) ht hn' n1 n2 n3 n4 q
    (restrictSupport S (fineSet S X) U) A' V (fun μ x hx hx' ↦ v2 μ x ⟨hx, hx'⟩)
    (HasMargin.baseFieldBounds (S := setDomains S 27 (by norm_num) (fullSeq S j hj).Ω
      (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top
      (fullSeq S j hj).cubes h4) ht.le (fun i hi ↦ ite_eq_right (by omega)) v3 v4)
    (fun b ↦ v1 b.val.1 b.val.2 b.2) hA hA₁ hA₂ hq (IsOfSize.changeDomains hqs) hqU).2
      α₀ α₁ α₀ n5 n6 le_rfl

omit [NeZero N] in
/-- The values of a form which is restricted to the bonds of a set, on these bonds. -/
theorem formValue_restrictForm {X : Set (Tor (ellT S.L S.mT))}
    (A : Form1 N (SequenceAverages.N0 S)) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ bondsOf (fineSet S X) μ) : formValue S X (restrictForm S X A) μ x = A μ x :=
  formValue_on S (restrictForm S X A) hx

/-- **`lem:sets-in-spaces` for a pair with the explicit conditions** on an interior domain of the
scale `j`: with the numbers of `exists_margin_rep`, the pair lies in `𝔘^c_j(X; α₀, α₁)` with its
gauge field as the real part and the form of (E3), if `d_jρ_{1,j} ≤ n'` and
`d_jρ_{0,j}/C_J ≤ α₀`.  The second entry is read at the interior bonds only. -/
theorem exists_explicit_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ}
    (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm c : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM →
      S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {P : PairData S N}, P.j ≤ S.k → 4 * (S.L ^ P.j + 2) < SequenceAverages.N0 S →
      P.IsInterior → ∀ {t n' α₀ α₁ : ℝ}, 0 < t → 0 < n' →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + n') ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → n' ≤ 1 / 512 → Crm * (t + n') ≤ α₀ → n' ≤ α₁ →
      (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
      HasMargin hG S P.j P.X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k P.j) t P.U →
    ∀ {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {F : BaseForms N S},
      ExplicitConditions S G Q.βd P.Ω P.j P.X d ρ₀ ρ₁ CJ P.Ub P.J P.U F.A F.K F.ψ F.p →
      d P.j * ρ₁ P.j ≤ n' → d P.j * (ρ₀ P.j / CJ) ≤ α₀ →
    ∀ q : RetainedSmallField.PairOn (N := N) S P.X, q.1 = restrictSupport S (fineSet S P.X) P.Ub →
      (∀ b : XBonds S P.X, IsInteriorBond S (fineSet S P.X) b.val.1 b.val.2 →
        q.2 b = P.J b.val.1 b.val.2) → (∀ b, q.2 b ∈ G.lieC) →
      PairSpaceRep Q P.j P.X α₀ α₁ α₀ q (restrictSupport S (fineSet S P.X) P.U)
        (restrictForm S P.X F.A) := by
  obtain ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc, H⟩ :=
    exists_margin_rep G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc, ?_⟩
  intro S Q hSL hSame hϱ hmc hm₁ hRM P hj hN hint t n' α₀ α₁ ht hn' n1 n2 n3 n4 n5 n6 n7 n8 hmar
    d ρ₀ ρ₁ CJ F hF hd₁ hd₀ q hq₁ hq₂ hq
  have hs := Lattices.sp_pos (k := S.k) S.Lpos P.j
  have hα₀ : 0 ≤ α₀ := (mul_pos hCrm (add_pos ht hn')).le.trans n5
  have hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S P.X) μ, P.U μ x =
      supportedConfigValue S (fineSet S P.X) (restrictSupport S (fineSet S P.X) P.U) μ x :=
    fun μ x hx ↦ (supportedConfigValue_restrict_apply P.X P.U μ x hx).symm
  refine H S Q hSL hSame hϱ hmc hm₁ hRM hj ht hn' n1 n2 n3 n4 n5 n6 n7 n8 hmar q _
    (fun b ↦ hF.form_mem _ _ b.2) ?_ ?_ hq ?_ fun b ↦ ?_
  · refine (le_div_iff₀' hs).1 ((supOn_le_iff (div_nonneg hn'.le hs.le)).2 fun b hb ↦ ?_)
    rw [formValue_restrictForm F.A hb]
    exact (le_div_iff₀' hs).2 ((hF.form_sup _ _ (hint.inLayer hb.1) _ hb).trans hd₁)
  · refine (le_div_iff₀' (pow_pos hs 2)).1
      ((supOn_le_iff (div_nonneg hn'.le (pow_pos hs 2).le)).2 fun b hb ↦ ?_)
    refine (le_div_iff₀' (pow_pos hs 2)).2 (le_trans (le_of_eq ?_)
      ((hF.form_grad _ _ (hint.inLayer hb.1) _ _ hb).trans hd₁))
    have h₁ : b.2.2 ∈ bondsOf (fineSet S P.X) b.1 := ⟨hb.1, hb.2.1⟩
    simp only [Transports.gradU, Dfw]
    rw [← hU _ _ h₁, formValue_restrictForm F.A ⟨hb.1, hb.2.2.1⟩,
      formValue_restrictForm F.A ⟨hb.2.1, hb.2.2.2⟩]
  · exact ⟨hα₀, F.K, F.ψ, F.p, hF.divergenceForms hN hint hα₀ hd₀ hU fun μ x hx ↦
      (formValue_on S q.2 hx.1).trans (hq₂ ⟨(μ, x), hx.1⟩ hx)⟩
  · rw [hq₁]
    exact hF.rep _ _ b.2

/-- **`cor:sets-second-family`** (Core) for the pairs which are joined to real pairs: with the
numbers of `lem:sets-in-spaces`, a pair of `𝔈_j(X; ρ)` on an interior domain of its scale, whose
gauge field is regular on a margin of `X`, is a pair of `𝔓_j(X)` for the constants
`(ρ̄, α₀, α₁)`, if `ρ_{0,i} ≤ ρ̄₀` and `ρ_{1,i} ≤ ρ̄₁` at the scales `i ≤ j`.  For the pairs over
roots with regular margins the hypothesis on the gauge field is `Formed.hasMargin`
(`lem:gauge-margin`). -/
theorem exists_joined_mem_derivedOver (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ}
    (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm c : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM →
      S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {ρ : StepRadii}, ρ.IsValid N S.L → ∀ {𝓡 : Set (Root S N)} {P : PairData S N}
      {F : BaseForms N S}, JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F) → P.j ≤ S.k →
      4 * (S.L ^ P.j + 2) < SequenceAverages.N0 S → P.IsInterior → P.IsSeparated →
    ∀ {t α₀ α₁ : ℝ}, 0 < t → 0 < ρ.ρ₁ P.j →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ →
      (S.L : ℝ) ^ S.mM * (t + ρ.ρ₁ P.j) ≤ cdl → Real.sqrt N * t ≤ 1 / 512 →
      ρ.ρ₁ P.j ≤ 1 / 512 → Crm * (t + ρ.ρ₁ P.j) ≤ α₀ → ρ.ρ₁ P.j ≤ α₁ → ρ.ρ₀ P.j / ρ.CJ ≤ α₀ →
      (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
      HasMargin hG S P.j P.X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k P.j) t P.U →
    ∀ {r₀ r₁ : ℝ}, (∀ i ≤ P.j, ρ.ρ₀ i ≤ r₀) → (∀ i ≤ P.j, ρ.ρ₁ i ≤ r₁) →
    ∀ (cD : ℝ) (𝓡₀ : Set (Root S N)) (q : RetainedSmallField.PairOn (N := N) S P.X),
      q.1 = restrictSupport S (fineSet S P.X) P.Ub →
      (∀ b : XBonds S P.X, IsInteriorBond S (fineSet S P.X) b.val.1 b.val.2 →
        q.2 b = P.J b.val.1 b.val.2) → (∀ b, q.2 b ∈ G.lieC) →
      (q, restrictSupport S (fineSet S P.X) P.U) ∈
        derivedOver Q ρ r₀ r₁ cD 𝓡 𝓡₀ P.j α₀ α₁ P.X := by
  obtain ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc, H⟩ :=
    exists_explicit_rep G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc, ?_⟩
  intro S Q hSL hSame hϱ hmc hm₁ hRM ρ hρ 𝓡 P F hP hj hN hint hsep t α₀ α₁ ht hρ₁ n1 n2 n3 n4 n5
    n6 n7 n8 n9 hmar r₀ r₁ hr₀ hr₁ cD 𝓡₀ q hq₁ hq₂ hq
  have hd := (hρ.factor_mem .large (le_refl P.j)).2
  exact ⟨_, _, hP.isDeepPair_third (hSL ▸ hR₀) hρ hsep subset_rfl hint hr₀ hr₁, hq₁, hq₂, rfl, _,
    H S Q hSL hSame hϱ hmc hm₁ hRM hj hN hint ht hρ₁ n1 n2 n3 n4 n5 n6 n8 n9 hmar hP.mem.2
      (mul_le_of_le_one_left hρ₁.le hd)
      ((mul_le_of_le_one_left (div_nonneg (hρ.ρ₀_nonneg _)
        (zero_le_one.trans hρ.one_le_CJ)) hd).trans n7) q hq₁ hq₂ hq⟩

omit [NeZero N] in
/-- The gauge field `1` is regular on every margin, with every constant. -/
theorem hasMargin_one (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasMargin hG S j X d t 1 := by
  refine ⟨1, fun _ _ _ ↦ rfl, fun _ _ _ ↦ G.carrier.one_mem, fun μ ν x _ ↦ ?_, fun μ x _ _ ↦ ?_⟩
  · have h : plaq (1 : Config N (SequenceAverages.N0 S)) μ ν x = 1 :=
      SmallPlaquettes.plaq_triv μ ν x
    rw [h, Units.val_one, sub_self, SupportCont.hs_zero]
    positivity
  · have h : current (SequenceAverages.a0 S : ℂ) hG (1 : Config N (SequenceAverages.N0 S)) μ x =
        0 :=
      congrFun (congrFun (current_one _ hG) μ) x
    rw [h, norm_zero]
    exact div_nonneg ht (pow_pos (Lattices.sp_pos (k := S.k) S.Lpos j) 3).le

/-- **`lem:trivial-coordinates`(i) with `cor:sets-second-family`** (Core): there are `m₁` and
`c > 0`, which depend on `G`, `L` and the constants of the derived configurations only, such that
the pair of a quintuple `P` with `𝒩_X(P) < 1` lies in `𝔓_j(X)` for the constants
`(ρ̄, α₀, α₁)`, with the gauge field `1`, if the trivial pair is a root, `Mρ_{1,j} ≤ c`,
`ρ_{1,j} ≤ cα₀`,
`ρ_{1,j} ≤ α₁`, `ρ_{0,j} ≤ C_Jα₀` and `L²α₀ ≤ c`, `Lα₁ ≤ c`.  The set `X` is arbitrary. -/
theorem exists_quint_mem_derivedOver (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ (m₁ : ℕ) (c : ℝ), 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM →
      S.L * (21 * S.L * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {ρ : StepRadii}, ρ.IsValid N S.L → (∀ i, 0 < ρ.ρ₀ i) → 0 < ρ.c →
    ∀ {𝓡 : Set (Root S N)} {k' : ℕ}, trivialRoot S N k' ∈ 𝓡 →
    ∀ {j : ℕ}, j + 1 ≤ S.k → j + 1 ≤ k' → 4 * (S.L ^ j + 2) < SequenceAverages.N0 S →
    ∀ {α₀ α₁ : ℝ}, 0 < ρ.ρ₁ j → (S.L : ℝ) ^ S.mM * ρ.ρ₁ j ≤ c → ρ.ρ₁ j ≤ c * α₀ →
      ρ.ρ₁ j ≤ α₁ → ρ.ρ₀ j / ρ.CJ ≤ α₀ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ {r₀ r₁ : ℝ}, (∀ i ≤ j, ρ.ρ₀ i ≤ r₀) → (∀ i ≤ j, ρ.ρ₁ i ≤ r₁) →
    ∀ (cD : ℝ) (𝓡₀ : Set (Root S N)) {X : Set (Tor (ellT S.L S.mT))} {P : QCoord hG S},
      semZ hG S X j Q.βd (ρ.trivWeights S.L j) P < 1 →
    ∀ q : RetainedSmallField.PairOn (N := N) S X,
      q.1 = restrictSupport S (fineSet S X) (P.toQuint.cfg (aC S)) →
      (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
        q.2 b = P.toQuint.second (aC S) hG b.val.1 b.val.2) → (∀ b, q.2 b ∈ G.lieC) →
      (q, restrictSupport S (fineSet S X) 1) ∈ derivedOver Q ρ r₀ r₁ cD 𝓡 𝓡₀ j α₀ α₁ X := by
  obtain ⟨m₁, hBox⟩ := retained_landau_box R₀ G hG hGc hconn
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ :=
    (by omega : 2 ≤ 21 * R₀.L).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  obtain ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc, H⟩ :=
    exists_joined_mem_derivedOver G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨m₁, min c (min (cdl / 2) (min (1 / 512) (1 / (2 * Crm)))), by positivity, ?_⟩
  intro S Q hSL hSame hϱ hmc hm₁ hRM ρ hρ h0 hρc 𝓡 k' h𝓡 j hj hk' hN α₀ α₁ hρ₁ n1 n2 n3 n4 n5 n6
    r₀ r₁ hr₀ hr₁ cD 𝓡₀ X P hP q hq₁ hq₂ hq
  have hL : 28 ≤ S.L := hSL ▸ hR₀
  have hM : 1 ≤ S.mM := by
    by_contra h
    rw [Nat.lt_one_iff.1 (not_le.1 h), pow_zero] at hmc
    have := Nat.mul_pos (by omega : 0 < 2 * (27 + S.L)) (pow_pos S.Lpos Q.mc)
    have h₂ : 2 * (27 + S.L) ≤ 2 * (27 + S.L) * S.L ^ Q.mc :=
      Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)
    omega
  have hB : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hB₀ := zero_lt_one.trans_le hB
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hN₀ : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hα₀ : 0 < α₀ := (div_pos (h0 j) (zero_lt_one.trans_le hρ.one_le_CJ)).trans_le n4
  have e₂ : (S.L : ℝ) ^ S.mM * ρ.ρ₁ j ≤ cdl / 2 :=
    n1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₃ : ρ.ρ₁ j ≤ 1 / 512 := (le_mul_of_one_le_left hρ₁.le hB).trans
    (n1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have e₄ : Crm * ρ.ρ₁ j ≤ α₀ / 2 := by
    have h := n2.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) hα₀.le)
    calc Crm * ρ.ρ₁ j ≤ Crm * (1 / (2 * Crm) * α₀) := mul_le_mul_of_nonneg_left h hCrm.le
      _ = α₀ / 2 := by field_simp
  -- the constant of the margin is free
  obtain ⟨t, ht, t₁, t₂, t₃, t₄⟩ : ∃ t : ℝ, 0 < t ∧
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ ∧ (S.L : ℝ) ^ S.mM * t ≤ cdl / 2 ∧
      Real.sqrt N * t ≤ 1 / 512 ∧ Crm * t ≤ α₀ / 2 := by
    refine ⟨min (c₅ / (20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM)) (min (cdl / 2 / (S.L : ℝ) ^ S.mM)
      (min (1 / 512 / Real.sqrt N) (α₀ / 2 / Crm))), by positivity, ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
    · exact (le_div_iff₀' hB₀).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀' hN₀).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (le_div_iff₀' hCrm).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨F, hF⟩ := joined_quint (Q := Q) (Ω := fun _ ↦ univ)
    (AverageHolo.carrier_le_complexified G hGc hconn) hL hM hρ
    h0 hρc hj h𝓡 hk' rfl (fun _ _ ↦ subset_rfl) hP
  have hsep : PairData.IsSeparated (S := S) (N := N) ⟨j, fun _ ↦ univ, X, P.toQuint.cfg (aC S),
      P.toQuint.second (aC S) hG, 1⟩ := ⟨rfl, fun _ _ _ _ _ _ ↦ mem_univ _⟩
  have s₁ : (S.L : ℝ) ^ S.mM * (t + ρ.ρ₁ j) ≤ cdl := by rw [mul_add]; linarith only [t₂, e₂]
  have s₂ : Crm * (t + ρ.ρ₁ j) ≤ α₀ := by rw [mul_add]; linarith only [t₄, e₄]
  have hRM' : S.L * (21 * R₀.L * S.L ^ m₁) ≤ S.L ^ S.mM := by rw [← hSL]; exact hRM
  exact H S Q hSL hSame hϱ hmc hm₁ hRM' hρ (hF.large hρ hsep) ((Nat.le_succ j).trans hj) hN
    (fun _ _ _ _ ↦ mem_univ _) hsep ht hρ₁ t₁ s₁ t₃ e₃ s₂ n3 n4
    (n5.trans (min_le_left _ _)) (n6.trans (min_le_left _ _)) (hasMargin_one _ _ _ ht.le) hr₀ hr₁
    cD 𝓡₀ q hq₁ hq₂ hq

end CoreLean.WilsonLoop

end
