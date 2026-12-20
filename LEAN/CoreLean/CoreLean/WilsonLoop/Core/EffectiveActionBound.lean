import CoreLean.WilsonLoop.Core.EffectiveAction
import CoreLean.WilsonLoop.Lattice.ActionBound

/-!
# Bounds of the effective action of a term

The effective action `A_m = −A(g_m(·)⁻², U) + 𝐄_m(U) + 𝐑_m(U) + 𝐁_m(U, A) − E` of a term of a
density (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:density`; [WL]
`eq:effective-action`) is a finite sum: over the scales `1 ≤ j ≤ m`, the points and the domains of
the lattices of the finite torus.  Each of its summands is bounded at the backgrounds which lie in
the domains of the terms (Core, `def:density`(v)): the action of a gauge field
(`norm_weightedAction_le`), the regular terms (`def:regular-terms`(iii), `def:derived-terms`(iii)),
the `𝐑`-terms (`def:other-terms`(i)) and the boundary terms (`def:other-terms`(ii)) on their
domains.  So the effective action is bounded, uniformly in the background, the fluctuation fields,
the pending variables and the boundary fields (`TermAction.exists_norm_eval_le`).  The relic terms
are only bounded above at the real arguments of their domains (`def:other-terms`(iii)), and so is
the real part of their sum (`TermAction.exists_re_relicPart_le`).  These are the bounds of the proof
of `lem:step-term` ("The identity of the step": "It is bounded, the terms being bounded, the relic
terms bounded above, and the action of a configuration on the finite torus being bounded").

## Main statements

* `CoreLean.WilsonLoop.RegularFamily.norm_sumIn_le`: the sum `𝐄(Λ, U, z)` of a family of regular
  terms bounded on its sets is bounded by the sum of the bounds over the domains of the sum.
* `CoreLean.WilsonLoop.TermAction.norm_regularPart_le`, `TermAction.norm_rPart_le`,
  `TermAction.norm_boundaryPart_le`: explicit bounds of `𝐄_m`, `𝐑_m` and `𝐁_m` at a background in
  the domains of the terms, independent of the background.
* `CoreLean.WilsonLoop.TermAction.exists_norm_eval_le`: the effective action is bounded at the
  gauge fields in the domains of the terms.
* `CoreLean.WilsonLoop.TermAction.re_relicPart_le`, `TermAction.exists_re_relicPart_le`: the real
  part of the sum of the relic terms is bounded above at the real arguments.

## Implementation notes

The bounds of the terms enter as functions `b j X` of the scale and the domain: the Core's are
`E₀ e^{-κ d_j(X)}`, `ϱ_j e^{-κ d_j(X)}` and `B₀ e^{-κ d_j(X)}` (`RegularFamily.IsRegular.norm_le`,
`RTermFamily.IsBounded.norm_le`, `BoundaryFamily.IsBounded.norm_le`), but only the existence of a
bound at each domain is used.

## References

* Core, `eq:density`, `def:density`(ii)–(v), `def:regular-terms`, `def:derived-terms`,
  `def:other-terms`, the proof of `lem:step-term`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The sums of the regular terms -/

namespace RegularFamily

variable {n : ℕ} [NeZero n] {π c : CubeGrid n} {G : GaugeGroup N} {a : ℂ} {hG : G.LieInput}

/-- **The sum of a family of regular terms over the domains in `Λ` is bounded** (Core,
`eq:regular-sum`, `def:regular-terms`(iii)): if the terms are bounded by `b X` on the sets `𝔘 X`
and the pairs of `V` at the domains in `Λ` lie in these sets, then
`|𝐄(Λ, V, z)| ≤ ∑_{X ∈ 𝐃_j, z ∈ X ⊂ Λ} b X`. -/
theorem norm_sumIn_le {E : RegularFamily N π c} {𝔘 : PairSets N π} {b : Finset π.Idx → ℝ}
    (hE : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X), ∀ q ∈ 𝔘 X,
      ‖E X q z‖ ≤ b X)
    {Λ : Finset (Site n)} {V : Config N n}
    (hV : ∀ X ∈ Cubes.domains π.num, π.unionSites X ⊆ Λ → PairOn.ofCurrent a hG _ V ∈ 𝔘 X)
    (z : c.Idx) :
    ‖E.sumIn a hG Λ V z‖ ≤
      ∑ X ∈ (Cubes.domains π.num).filter
        (fun X ↦ z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ Λ), b X := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun X hX ↦ ?_)
  obtain ⟨hXd, hz, hXΛ⟩ := by simpa only [mem_filter] using hX
  exact hE X hXd z hz _ (hV X hXd hXΛ)

end RegularFamily

/-! ### The parts of the effective action -/

namespace TermAction

variable {C : CubeSystem} {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {m : ℕ}
  {ℓ : Label C m} {G : GaugeGroup N} {a : ℂ} {hG : G.LieInput}

/-- The domains of the `𝐑`-part are the domains `X ∈ 𝐃_{j+1}` in `Λ_{j+1}^{∼-1}` which are not
collected. -/
theorem mem_rDomains {j : Fin m} {X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} :
    X ∈ T.rDomains ℓ j ↔ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num ∧
      (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.innerΛ (j + 1) (ℓ.succ_le_k j) ∧
      X ∉ T.collected (j + 1) (ℓ.succ_le_k j) := by
  classical
  simp only [rDomains, mem_filter]

/-- **The regular part is bounded at a background in the sets of the regular terms** (Core,
`def:density`(ii), (v); `def:regular-terms`(iii), `def:derived-terms`(iii)): if the terms of
`𝐄^{(j)}` and `𝐄^{(j)}_c` are bounded by `bE j X` and `bEc j X` on the sets `𝔘` and `𝔓`, and the
pairs of `U` and of `1` at the domains in `Λ_j` lie in these sets, then `|𝐄_m(U)|` is at most
`∑_j [∑_{z ∈ T^{(j)} ∩ Λ_j^{∼-1}} 2 ∑_{X ∈ 𝐃_j, z ∈ X ⊂ Λ_j} (bE j X + bEc j X)
  + 12 |β_j + β^c_j| ∑_x |φ_j(x)|]`, independently of the gauge field `U`. -/
theorem norm_regularPart_le {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
    {bE bEc : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (hE : ∀ j : Fin m, ∀ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
      ∀ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
        ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X),
      ∀ q ∈ 𝔘 (j + 1) (ℓ.succ_le_k j) X, ‖D.E (j + 1) (ℓ.succ_le_k j) X q z‖ ≤ bE j X)
    (hEc : ∀ j : Fin m, ∀ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
      ∀ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
        ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X),
      ∀ q ∈ 𝔓 (j + 1) (ℓ.succ_le_k j) X, ‖D.Ec (j + 1) (ℓ.succ_le_k j) X q z‖ ≤ bEc j X)
    {U : Config N C.size} (hU : U.IsGaugeField)
    (hmem : ∀ (j : Fin m), ∀ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
      (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1) → ∀ V ∈ ({U, 1} : Set _),
        PairOn.ofCurrent a hG _ V ∈ 𝔘 (j + 1) (ℓ.succ_le_k j) X ∧
          PairOn.ofCurrent a hG _ V ∈ 𝔓 (j + 1) (ℓ.succ_le_k j) X) :
    ‖T.regularPart D ℓ a hG U‖ ≤ ∑ j : Fin m,
      (∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
          2 * ∑ X ∈ (Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num).filter
            (fun X ↦ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
                ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X) ∧
              (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1)),
            (bE j X + bEc j X) +
        |D.β (j + 1) + D.βc (j + 1)| * (12 * ∑ x, |T.cutoff (j + 1) x|)) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sub_le _ _).trans ?_)
  refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)) ?_
  · have hs : ∀ V ∈ ({U, 1} : Set (Config N C.size)),
        ‖(D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) V z‖ +
          ‖(D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) V z‖ ≤
        ∑ X ∈ (Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num).filter
            (fun X ↦ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
                ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X) ∧
              (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1)),
          (bE j X + bEc j X) := fun V hV ↦ by
      rw [sum_add_distrib]
      exact add_le_add
        (RegularFamily.norm_sumIn_le (hE j) (fun X hX hXΛ ↦ (hmem j X hX hXΛ V hV).1) z)
        (RegularFamily.norm_sumIn_le (hEc j) (fun X hX hXΛ ↦ (hmem j X hX hXΛ V hV).2) z)
    have hU' := hs U (by simp)
    have h1 := hs 1 (by simp)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
    linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_weightedAction_le _ hU) (abs_nonneg _)

/-- **The `𝐑`-part is bounded at a background in the domains of the `𝐑`-terms** (Core,
`def:density`(iii), (v); `def:other-terms`(i)): if the terms of `𝐑^{(j)}` at the domains of the
`𝐑`-part are bounded by `bR j X` on their domains, which contain the pairs of `U` and of `1`, then
`|𝐑_m(U)| ≤ ∑_j ∑_X 2 bR j X`. -/
theorem norm_rPart_le
    {bR : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (hR : ∀ j : Fin m, ∀ X ∈ T.rDomains ℓ j, ∀ q ∈ (T.R (j + 1) (ℓ.succ_le_k j)).domain X,
      ‖T.R (j + 1) (ℓ.succ_le_k j) X q‖ ≤ bR j X)
    {U : Config N C.size}
    (hmem : ∀ (j : Fin m), ∀ X ∈ T.rDomains ℓ j, ∀ V ∈ ({U, 1} : Set _),
      PairOn.ofCurrent a hG _ V ∈ (T.R (j + 1) (ℓ.succ_le_k j)).domain X) :
    ‖T.rPart ℓ a hG U‖ ≤ ∑ j : Fin m, ∑ X ∈ T.rDomains ℓ j, 2 * bR j X := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun X hX ↦ (norm_sub_le _ _).trans ?_))
  linarith [hR j X hX _ (hmem j X hX U (by simp)), hR j X hX _ (hmem j X hX 1 (by simp))]

/-- **The boundary part is bounded at a background in the domains of the boundary terms** (Core,
`def:density`(iii), (v); `def:other-terms`(ii)): if the terms of `𝐁^{(j)}` at the domains of the
boundary part are bounded by `bB j X` on their domains at the fluctuation fields `F` and the
pending variables `p`, and these domains contain the arguments `(U, 1, h)`, then
`|𝐁_m(U, A)| ≤ ∑_j ∑_X bB j X`. -/
theorem norm_boundaryPart_le
    {bB : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    {F : ScaleForms N C.size} {p : P}
    (hB : ∀ j : Fin m, ∀ X ∈ ℓ.boundaryDomains j,
      ∀ t ∈ (T.B (j + 1) (ℓ.succ_le_k j)).domain X F p,
        ‖T.B (j + 1) (ℓ.succ_le_k j) X t.1 F p t.2.1 t.2.2‖ ≤ bB j X)
    {U : Config N C.size} {h : ScaleForms N C.size}
    (hmem : ∀ (j : Fin m), ∀ X ∈ ℓ.boundaryDomains j,
      (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
        (T.B (j + 1) (ℓ.succ_le_k j)).domain X F p) :
    ‖T.boundaryPart ℓ a hG U F p h‖ ≤ ∑ j : Fin m, ∑ X ∈ ℓ.boundaryDomains j, bB j X :=
  (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun X hX ↦ hB j X hX _ (hmem j X hX)))

/-- **The effective action is bounded at the gauge fields in the domains of the terms** (Core,
`eq:density`, `def:density`(v); the proof of `lem:step-term`, "the terms being bounded … and the
action of a configuration on the finite torus being bounded"): if the regular terms are bounded on
the sets `𝔘` and `𝔓`, and the `𝐑`-terms and the boundary terms on their domains, then there is
`M` with `|A_m(U)| ≤ M` at every gauge field `U`, all fluctuation fields `F`, pending variables `p`
and boundary fields `h` at which the background lies in the domains of the terms
(`BackgroundIn`). -/
theorem exists_norm_eval_le {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
    {bE bEc bR bB : (j : Fin m) → Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℝ}
    (hE : ∀ j : Fin m, ∀ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
      ∀ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
        ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X),
      ∀ q ∈ 𝔘 (j + 1) (ℓ.succ_le_k j) X, ‖D.E (j + 1) (ℓ.succ_le_k j) X q z‖ ≤ bE j X)
    (hEc : ∀ j : Fin m, ∀ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
      ∀ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn
        ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X),
      ∀ q ∈ 𝔓 (j + 1) (ℓ.succ_le_k j) X, ‖D.Ec (j + 1) (ℓ.succ_le_k j) X q z‖ ≤ bEc j X)
    (hR : ∀ j : Fin m, ∀ X ∈ T.rDomains ℓ j, ∀ q ∈ (T.R (j + 1) (ℓ.succ_le_k j)).domain X,
      ‖T.R (j + 1) (ℓ.succ_le_k j) X q‖ ≤ bR j X)
    (hB : ∀ j : Fin m, ∀ X ∈ ℓ.boundaryDomains j, ∀ F p,
      ∀ t ∈ (T.B (j + 1) (ℓ.succ_le_k j)).domain X F p,
        ‖T.B (j + 1) (ℓ.succ_le_k j) X t.1 F p t.2.1 t.2.2‖ ≤ bB j X) :
    ∃ M, ∀ (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size),
      U.IsGaugeField → T.BackgroundIn ℓ a hG 𝔘 𝔓 U F p h → ‖T.eval D ℓ a hG U F p h‖ ≤ M := by
  exact ⟨_, fun U F p h hU hb ↦ (norm_sub_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans <| add_le_add
        ((norm_add_le _ _).trans <| add_le_add
          ((norm_neg _).trans_le (norm_weightedAction_le _ hU))
          (norm_regularPart_le hE hEc hU hb.regular))
        (norm_rPart_le hR hb.rTerm))
      (norm_boundaryPart_le (fun j X hX ↦ hB j X hX F p) hb.boundary))
    (Complex.norm_real _).le⟩

/-- **The real part of the sum of the relic terms is bounded above at the real arguments** (Core,
`def:other-terms`(iii): a relic term is "real and bounded above at the real arguments of its
domain"): if the relic term of every relic region `r` has its real part at most `bRel r` at the
real arguments of its domain, and the domains contain the arguments `(U, 1, h)` at a gauge field
`U` with values in `G`, a real spacing, and fluctuation and boundary fields with values in `𝔤`,
then the real part of the relic part is at most `∑_r bRel r`. -/
theorem re_relicPart_le {F : ScaleForms N C.size} {p : P}
    {bRel : (r : ℕ × Finset (Site C.size)) → r ∈ ℓ.relics → ℝ}
    (hrel : ∀ r (hr : r ∈ ℓ.relics),
      ∀ t ∈ (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
          {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p,
        BoundaryFamily.IsRealArg G t.1 F t.2.1 t.2.2 →
        ((T.relic r (ℓ.relic_scale_le_k hr)).term {(T.relic r (ℓ.relic_scale_le_k hr)).cube}
          t.1 F p t.2.1 t.2.2).re ≤ bRel r hr)
    (ha : a.im = 0) {U : Config N C.size} (hU : LatticeKappa.IsGField G U)
    (hF : ∀ i μ x, F i μ x ∈ G.lie) {h : ScaleForms N C.size} (hh : ∀ i μ x, h i μ x ∈ G.lie)
    (hmem : ∀ r (hr : r ∈ ℓ.relics), (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
      (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
        {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p) :
    (T.relicPart ℓ a hG U F p h).re ≤ ∑ r ∈ ℓ.relics.attach, bRel r.1 r.2 := by
  simp only [relicPart, Complex.re_sum]
  exact sum_le_sum fun r _ ↦ hrel r.1 r.2 _ (hmem r.1 r.2)
    ⟨PairOn.isReal_ofCurrent hG ha hU, hF, fun _ ↦ G.carrier.one_mem, fun i ↦ hh (i + 1)⟩

/-- **The real part of the sum of the relic terms is bounded above** uniformly at the real
arguments in the domains (`re_relicPart_le`), when each relic term is bounded above at the real
arguments of its domain (Core, `def:other-terms`(iii); `BoundaryFamily.IsRelicTerm.bddAbove`). -/
theorem exists_re_relicPart_le
    (hrel : ∀ r (hr : r ∈ ℓ.relics), ∃ M : ℝ, ∀ F p,
      ∀ t ∈ (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
          {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p,
        BoundaryFamily.IsRealArg G t.1 F t.2.1 t.2.2 →
        ((T.relic r (ℓ.relic_scale_le_k hr)).term {(T.relic r (ℓ.relic_scale_le_k hr)).cube}
          t.1 F p t.2.1 t.2.2).re ≤ M)
    (ha : a.im = 0) :
    ∃ M, ∀ (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size),
      LatticeKappa.IsGField G U → (∀ i μ x, F i μ x ∈ G.lie) → (∀ i μ x, h i μ x ∈ G.lie) →
      (∀ r (hr : r ∈ ℓ.relics), (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
        (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
          {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p) →
      (T.relicPart ℓ a hG U F p h).re ≤ M := by
  choose M hM using hrel
  exact ⟨_, fun U F p h hU hF hh hmem ↦
    re_relicPart_le (fun r hr ↦ hM r hr F p) ha hU hF hh hmem⟩

end TermAction

end WilsonLoop

end CoreLean
