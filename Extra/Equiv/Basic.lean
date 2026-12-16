/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Basic

/-! The `Equiv` structure and its groupoid API (`refl`, `symm`, `trans`) are in Batteries. -/

@[expose] public section

def ULift.equiv.{u,v} (α : Type v) : Equiv α (ULift.{u,v} α) where
  toFun := ULift.up
  invFun := ULift.down
