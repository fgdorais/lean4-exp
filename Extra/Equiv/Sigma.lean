/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic
public import Extra.Tactic.Cast

@[expose] public section

namespace Sigma

def equivFst {α₁ α₂ : Type _} {β : α₁ → Type _} (e : Equiv α₁ α₂) :
    Equiv ((x₁ : α₁) × β x₁) ((x₂ : α₂) × β (e.invFun x₂)) where
  toFun | ⟨x₁, y₁⟩ => ⟨e.toFun x₁, (e.invFun_toFun x₁).symm ▸ y₁⟩
  invFun | ⟨x₂, y₂⟩ => ⟨e.invFun x₂, y₂⟩
  left_inv | ⟨_, _⟩ => by ext; exact e.invFun_toFun ..; elim_cast; rfl
  right_inv | ⟨_, _⟩ => by ext; exact e.toFun_invFun ..; elim_cast; rfl

def equivSnd {α : Type _} {β₁ : α → Type _} {β₂ : α → Type _} (e : (x : α) → Equiv (β₁ x) (β₂ x)) :
    Equiv ((x : α) × β₁ x) ((x : α) × β₂ x) where
  toFun | ⟨x, y₁⟩ => ⟨x, (e x).toFun y₁⟩
  invFun | ⟨x, y₂⟩ => ⟨x, (e x).invFun y₂⟩
  left_inv | ⟨_, _⟩ => by ext; rfl; elim_cast; exact (e _).invFun_toFun ..
  right_inv | ⟨_, _⟩ => by ext; rfl; elim_cast; exact (e _).toFun_invFun ..

protected def equiv {α₁ α₂ : Type _} {β₁ : α₁ → Type _} {β₂ : α₂ → Type _} (e : Equiv α₁ α₂)
    (f : (x : α₁) → Equiv (β₁ x) (β₂ (e.toFun x))) : Equiv ((x : α₁) × β₁ x) ((x : α₂) × β₂ x) :=
  (h1.trans h2).trans h3
where
  h1 := equivFst e
  h2 := equivSnd fun x₂ => f (e.invFun x₂)
  h3 := {
    toFun := fun ⟨x₁, y₁⟩ => ⟨x₁, (e.toFun_invFun x₁).symm ▸ y₁⟩
    invFun := fun ⟨x₂, y₂⟩ => ⟨x₂, (e.toFun_invFun x₂).symm ▸ y₂⟩
    left_inv | ⟨_, _⟩ => by ext; rfl; elim_cast; rfl
    right_inv | ⟨_, _⟩ => by ext; rfl; elim_cast; rfl
    }

protected def equivProd (α β) : Equiv (α × β) (Sigma fun _ : α => β) where
  toFun | (x,y) => ⟨x,y⟩
  invFun | ⟨x,y⟩ => (x,y)
