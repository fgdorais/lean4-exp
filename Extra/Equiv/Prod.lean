/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic

@[expose] public section

namespace Prod

def idLeftEquiv (β) : Equiv (PUnit × β) β where
  toFun := Prod.snd
  invFun := (PUnit.unit, .)

def idRightEquiv (α) : Equiv (α × PUnit) α where
  toFun := Prod.fst
  invFun := (., PUnit.unit)

def commEquiv (α β) : Equiv (α × β) (β × α) where
  toFun | (a, b) => (b, a)
  invFun | (b, a) => (a, b)

def assocEquiv (α β γ) : Equiv ((α × β) × γ) (α × (β × γ)) where
  toFun | ((a, b), c) => (a, (b, c))
  invFun | (a, (b, c)) => ((a, b), c)

protected def equiv {α₁ α₂ β₁ β₂} (e : Equiv α₁ α₂) (f : Equiv β₁ β₂) :
    Equiv (α₁ × β₁) (α₂ × β₂) where
  toFun | (x₁, y₁) => (e.toFun x₁, f.toFun y₁)
  invFun | (x₂, y₂) => (e.invFun x₂, f.invFun y₂)
  left_inv | (x₁, y₁) => by simp
  right_inv | (x₂, y₂) => by simp
