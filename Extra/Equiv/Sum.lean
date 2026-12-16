/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic

@[expose] public section

namespace Sum

def idLeftEquiv (β) : Equiv (Sum Empty β) β where
  toFun | inr b => b
  invFun := inr
  left_inv | inr _ => rfl

def idRightEquiv (α) : Equiv (Sum α Empty) α where
  toFun | inl a => a
  invFun := inl
  left_inv | inl _ => rfl

def commEquiv (α β) : Equiv (Sum α β) (Sum β α) where
  toFun | inl a => inr a | inr b => inl b
  invFun | inl b => inr b | inr a => inl a
  left_inv | inl _ => rfl | inr _ => rfl
  right_inv | inl _ => rfl | inr _ => rfl

def assocEquiv (α β γ) : Equiv (Sum (Sum α β) γ) (Sum α (Sum β γ)) where
  toFun
  | inl (inl a) => inl a
  | inl (inr b) => inr (inl b)
  | inr c => inr (inr c)
  invFun
  | inl a => inl (inl a)
  | inr (inl b) => inl (inr b)
  | inr (inr c) => inr c
  left_inv | inl (inl _) => rfl | inl (inr _) => rfl | inr _ => rfl
  right_inv | inl _ => rfl | inr (inl _) => rfl | inr (inr _) => rfl

protected def equiv {α₁ α₂ β₁ β₂} (e : Equiv α₁ α₂) (f : Equiv β₁ β₂) :
    Equiv (Sum α₁ β₁) (Sum α₂ β₂) where
  toFun
  | Sum.inl a₁ => Sum.inl (e.toFun a₁)
  | Sum.inr b₁ => Sum.inr (f.toFun b₁)
  invFun
  | Sum.inl a₂ => Sum.inl (e.invFun a₂)
  | Sum.inr b₂ => Sum.inr (f.invFun b₂)
  left_inv | .inl _ => by simp | .inr _ => by simp
  right_inv | .inl _ => by simp | .inr _ => by simp
