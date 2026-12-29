/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Algebra.Instances
import Algebra.Reflection.CommGroup

open Algebra
variable {α : Type _} (s : GroupSig α) [CommGroup s]

local infixr:70 " ⋆ " => s.op
local postfix:max "⁻¹" => s.inv
local notation "e" => s.id

example (a b c d : α) : (a ⋆ b)⁻¹ ⋆ (c ⋆ d⁻¹) = e ⋆ ((c ⋆ a⁻¹ ⋆ e) ⋆ b⁻¹ ⋆ d⁻¹) :=
  CommGroup.reflect s [a,b,c,d] rfl

open Notation in
example (x y z : Int) : x + (-y + z) + z + -1 = z + (x - (0 + y)) + z - 1 :=
  CommGroup.reflect Int.sig.toAddGroupSig [1,x,y,z] rfl
