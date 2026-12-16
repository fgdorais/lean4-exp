/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic

@[expose] public section

protected def Option.equiv {α β} (e : Equiv α β) : Equiv (Option α) (Option β) where
  toFun
  | some x => some (e.toFun x)
  | none => none
  invFun
  | some x => some (e.invFun x)
  | none => none
  left_inv
  | some _ => by simp only [e.invFun_toFun]
  | none => rfl
  right_inv
  | some _ => by simp only [e.toFun_invFun]
  | none => rfl
