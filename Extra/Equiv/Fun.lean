/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic
public import Extra.Tactic.Cast

@[expose] public section

namespace Fun

def equivND {α₁ α₂ β₁ β₂} (e : Equiv α₁ α₂) (f : Equiv β₁ β₂) : Equiv (α₁ → β₁) (α₂ → β₂) where
  toFun h₁ := f.toFun ∘ h₁ ∘ e.invFun
  invFun h₂ := f.invFun ∘ h₂ ∘ e.toFun
  left_inv _ := by funext; simp only [Function.comp, Equiv.invFun_toFun]
  right_inv _ := by funext; simp only [Function.comp, Equiv.toFun_invFun]

def equivFst {α₁ α₂} (β : α₁ → Sort _) (e : Equiv α₁ α₂) :
    Equiv ((x₁ : α₁) → β x₁) ((x₂ : α₂) → β (e.invFun x₂)) where
  toFun f₁ x₂ := f₁ (e.invFun x₂)
  invFun f₂ x₁ := e.invFun_toFun x₁ ▸ f₂ (e.toFun x₁)
  left_inv _ := by funext; elim_cast; rw [e.invFun_toFun]
  right_inv _ := by funext; elim_cast; rw [e.toFun_invFun]

def equivSnd {α} {β₁ : α → Sort _} {β₂ : α → Sort _} (e : (x : α) → Equiv (β₁ x) (β₂ x)) :
    Equiv ((x : α) → β₁ x) ((x : α) → β₂ x) where
  toFun f₁ x := (e x).toFun (f₁ x)
  invFun f₂ x := (e x).invFun (f₂ x)
  left_inv _ := by funext; exact (e _).invFun_toFun ..
  right_inv _ := by funext; exact (e _).toFun_invFun ..

protected def equiv {α₁ α₂} {β₁ : α₁ → Sort _} {β₂ : α₂ → Sort _} (e : Equiv α₁ α₂)
    (f : (x₁ : α₁) → Equiv (β₁ x₁) (β₂ (e.toFun x₁))) :
      Equiv ((x₁ : α₁) → β₁ x₁) ((x₂ : α₂) → β₂ x₂) :=
  (h1.trans h2).trans h3 where
  h1 := equivFst β₁ e
  h2 := equivSnd fun x₂ => f (e.invFun x₂)
  h3 := {
    invFun := fun m x => e.toFun_invFun x |>.symm ▸ m x
    toFun := fun n x => e.toFun_invFun x ▸ n x
    left_inv _ := by funext; elim_cast
    right_inv _ := by funext; elim_cast
  }
