import Mathlib

open SimpleGraph
open scoped Classical

universe u v

/-- An orientation chooses exactly one direction on every edge. -/
abbrev AvalQuestion55.Orientation {V : Type u} (G : SimpleGraph V) :=
  {arcs : V → V → Bool // ∀ a b : V,
    (G.Adj a b ↔ arcs a b = true ∨ arcs b a = true) ∧
      (arcs a b = true → arcs b a = false)}

def AvalQuestion55.Orientation.arc {V : Type u} {G : SimpleGraph V}
    (D : AvalQuestion55.Orientation G) (a b : V) : Prop :=
  D.val a b = true

/-- Paper colors indexed from zero. -/
noncomputable def AvalQuestion55.fullProfile {V : Type u} [Fintype V]
    (c : V → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun a => c a = i).card

noncomputable def AvalQuestion55.fullAscents {V : Type u} [Fintype V]
    (G : SimpleGraph V) (D : AvalQuestion55.Orientation G) (c : V → ℕ) : ℕ :=
  (Finset.univ.filter fun p : {p : V × V // AvalQuestion55.Orientation.arc D p.1 p.2} =>
    c p.val.1 < c p.val.2).card

/-- Definition 2.1 as the cardinal of each full-color monomial fiber. -/
noncomputable def AvalQuestion55.paperCoefficients {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : AvalQuestion55.Orientation G) (t : ℕ) (m : ℕ →₀ ℕ) : ℕ :=
  Nat.card {c : V → ℕ // ((∀ ⦃a b⦄, G.Adj a b → c a ≠ c b) ∧
    AvalQuestion55.fullAscents G D c = t) ∧ AvalQuestion55.fullProfile c = ⇑m}

/-- One entry for each actual orientation, even when its function equals another entry. -/
noncomputable def AvalQuestion55.paperMultiset {V : Type u} [Fintype V] (G : SimpleGraph V) :
    Multiset (ℕ → (ℕ →₀ ℕ) → ℕ) :=
  (Finset.univ : Finset (AvalQuestion55.Orientation G)).val.map
    (AvalQuestion55.paperCoefficients (G := G))

def wishpool_target_prop : Prop :=
  ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hH : H.IsTree)
    (h : AvalQuestion55.paperMultiset G = AvalQuestion55.paperMultiset H),
    Nonempty (G ≃g H)
