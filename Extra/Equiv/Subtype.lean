/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic

@[expose] public section

protected def Subtype.equiv {p₁ : α₁ → Prop} {p₂ : α₂ → Prop} (e : Equiv α₁ α₂)
    (h : ∀ x, p₁ x ↔ p₂ (e.toFun x)) : Equiv { x // p₁ x } { x // p₂ x} where
  toFun | ⟨x₁, h₁⟩ => ⟨e.toFun x₁, (h x₁).mp h₁⟩
  invFun | ⟨x₂, h₂⟩ => ⟨e.invFun x₂, (h (e.invFun x₂)).mpr ((e.toFun_invFun x₂).symm ▸ h₂)⟩
  left_inv | ⟨_, _⟩ => by ext; exact e.invFun_toFun ..
  right_inv | ⟨_, _⟩ => by ext; exact e.toFun_invFun ..
