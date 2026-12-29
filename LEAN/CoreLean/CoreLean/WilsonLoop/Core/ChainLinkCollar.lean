module

public import CoreLean.WilsonLoop.Core.LinkFamilyChainLink

/-!
# Link constants for a prescribed collar radius

The estimate of `eq:link-bounds` puts the two sources of `lem:collar-flow`
inside any positive radius after restricting the input size of `lem:chain-link`.
The maps, the radius for the regular data and the coefficient of the
boundary source stay fixed. This allows the choice of collar made for
`prop:third-configuration` after the original links have been chosen.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ν : FlowNumbers} {a b ϑf ϑ θ Cl : ℝ}

namespace LocalisedSetting

variable {S : Scales} {e e' R R' : ℕ} [NeZero R] [NeZero R']
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y : Finset (Site S.size)}

/-- Restrict the arguments of a link map to put its flow sources inside
the collar radius `a` (Core `eq:link-bounds`). -/
theorem IsChainLinkMap.restrict_collar {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}
    {χ : Site S.size → ℝ} {A : LinkArgument N S → Form1 N S.size}
    {E : LinkArgument N S → LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    {υ : LinkArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsChainLinkMap n Y hr hG ν b ϑf ϑ Cl U Z χ A E υ)
    (hν : 0 ≤ ν.rate) (hc : 0 ≤ Cl) (hθ : θ ≤ ϑ) (ha : θ ≤ a)
    (hs : (2 + 2 * Cl) * θ ≤ a) :
    𝔖.IsChainLinkMap n Y hr hG ν a ϑf θ Cl U Z χ A E υ where
  isChainLink τ hτ s hsz J hJ := by
    have l := h.isChainLink τ (hτ.trans hθ) s (hsz.trans hθ) J hJ
    have F := l.isFlowArgument
    refine { l with
      isFlowArgument := { F with
        le := hτ.trans ha
        isFlowSource := { F.isFlowSource with norm_le := ?_ } }
      link := fun u w Z' V d hZ hw hsum ↦ l.link u w Z' V d hZ hw (hsum.trans hθ) }
    intro x hx
    exact (l.source_le_of_isLinkArgument hJ hν hc hx).trans
      ((mul_le_mul_of_nonneg_left hsz (by positivity)).trans hs)
  holomorphic F _ _ J p hJ := h.holomorphic F J p <|
    hJ.mono fun _ ⟨τ, hτ, hj⟩ ↦ ⟨τ, hτ.trans hθ, hj.mono hθ⟩
  real τ hτ s hsz := h.real τ (hτ.trans hθ) s (hsz.trans hθ)

variable {M₁ : ℕ}

/-- The same radius restriction for every reference and boundary cut-off
of one setting of `lem:chain-link`. -/
theorem HasChainLink.restrict_collar (h : 𝔖.HasChainLink M₁ n Y hr hG ν b ϑf ϑ Cl)
    (hν : 0 ≤ ν.rate) (hc : 0 ≤ Cl) (hθ : θ ≤ ϑ) (ha : θ ≤ a)
    (hs : (2 + 2 * Cl) * θ ≤ a) :
    𝔖.HasChainLink M₁ n Y hr hG ν a ϑf θ Cl := by
  intro t ht U hU hax Z hZ χ hχ
  obtain ⟨A, E, υ, H⟩ := h t (ht.trans hθ) U hU hax Z hZ χ hχ
  exact ⟨A, E, υ, H.restrict_collar hν hc hθ ha hs⟩

end LocalisedSetting

variable {L eMc : ℕ} {K : MinimiserConstants G r L}

/-- For any positive flow radius one common choice works on all localised
domains and hole refinements in `lem:chain-link`, in particular on the
restricted collar of `prop:third-configuration`. -/
theorem MinimiserConstants.IsChainLinkConstants.exists_restrict_collar
    (h : K.IsChainLinkConstants hr hG eMc ν b ϑf ϑ Cl) (hν : 0 ≤ ν.rate) (ha : 0 < a) :
    ∃ θ ≤ ϑ, K.IsChainLinkConstants hr hG eMc ν a ϑf θ Cl := by
  have hc := h.nonneg
  let θ := min ϑ (min a (a / (2 + 2 * Cl)))
  have hθ : θ ≤ ϑ := min_le_left _ _
  obtain ⟨hta, ht⟩ := le_min_iff.mp (show θ ≤ min a (a / (2 + 2 * Cl)) from min_le_right _ _)
  have hs := (le_div_iff₀' (by positivity : 0 < 2 + 2 * Cl)).mp ht
  refine ⟨θ, hθ, ⟨lt_min h.pos (lt_min ha (by positivity)), h.pos_f, hc, ?_, ?_⟩⟩
  · intro S hS e R _ he D heMc hle hR n hn hn' hD eM heM hl hs' hg Y hY
    exact (h.localised hS D heMc hle hR n hn hn' hD eM heM hl hs' hg Y hY).restrict_collar
      hν hc hθ hta hs
  intro S hS e R _ he heMc 𝔖 hle hR n hn hn' eM heM hl hs' Y i W hY hw
  exact (h.hole hS 𝔖 hle hR n hn hn' eM heM hl hs' Y i W hY hw).restrict_collar
    hν hc hθ hta hs

end CoreLean.WilsonLoop
