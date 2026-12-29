/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Algebra.Instances
import Algebra.Reflection.Group

open Algebra
variable {α : Type _} (s : GroupSig α) [Group s] (a b c d : α)

local infixr:70 " ⋆ " => s.op
local postfix:max "⁻¹" => s.inv
local notation "e" => s.id

example : (a ⋆ b)⁻¹ ⋆ (c ⋆ d⁻¹) = e ⋆ b⁻¹ ⋆ ((a⁻¹ ⋆ e ⋆ c) ⋆ d⁻¹) :=
  Group.reflect s [a,b,c,d] rfl

open Notation in
example (x y z : Int) : x + (-y + z) + -1 = (x - (0 + y)) + z - 1 :=
  Group.reflect Int.sig.toAddGroupSig [1,x,y,z] rfl
