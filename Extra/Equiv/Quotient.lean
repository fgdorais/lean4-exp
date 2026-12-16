/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic

@[expose] public section

def Setoid.map (f : α → β) (s : Setoid β) : Setoid α where
  r x y := s.r (f x) (f y)
  iseqv := by
    constructor
    · intro _; exact Setoid.refl ..
    · intro _ _ h; exact Setoid.symm h
    · intro _ _ _ h₁ h₂; exact Setoid.trans h₁ h₂

instance (f : α → β) (s : Setoid β) [DecidableRel s.r] : DecidableRel (s.map f).r
  | x, y => inferInstanceAs (Decidable (s.r (f x) (f y)))

namespace Quotient

def equiv {α₁ α₂} {s₁ : Setoid α₁} {s₂ : Setoid α₂} (e : Equiv α₁ α₂)
    (H : ∀ x y : α₁, x ≈ y ↔ e.toFun x ≈ e.toFun y) : Equiv (Quotient s₁) (Quotient s₂) where
  toFun x := Quotient.liftOn x (fun x => Quotient.mk s₂ (e.toFun x)) $ by
    intro _ _ h
    apply Quotient.sound
    rw [←H]
    exact h
  invFun y := Quotient.liftOn y (fun y => Quotient.mk s₁ (e.invFun y)) $ by
    intro _ _ h
    apply Quotient.sound
    rw [H]
    rw [e.toFun_invFun, e.toFun_invFun]
    exact h
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ x => apply Quotient.sound; rw [H, e.toFun_invFun]; exact Setoid.refl _
  right_inv y := by
    induction y using Quotient.inductionOn with
    | _ y => apply Quotient.sound; rw [e.toFun_invFun]; exact Setoid.refl _
