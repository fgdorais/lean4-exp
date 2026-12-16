/-
Copyright © 2023 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic

@[expose] public section

protected def List.equiv (e : Equiv α β) : Equiv (List α) (List β) where
  toFun := List.map e.toFun
  invFun := List.map e.invFun
  left_inv _ := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv _ := by rw [map_map, e.toFun_comp_invFun, map_id]
