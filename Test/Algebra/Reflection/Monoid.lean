/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Algebra.Instances
import Algebra.Reflection.Monoid

open Algebra
variable {α : Type _} (s : MonoidSig α) [Monoid s] (a b c d : α)

local infix:70 " ⋆ " => s.op
local notation "e" => s.id

example : (a ⋆ b) ⋆ (c ⋆ (e ⋆ d)) = (a ⋆ e) ⋆ ((b ⋆ c) ⋆ d) :=
  Monoid.reflect s [a,b,c,d] rfl

open Notation in
example (x y z : Nat) : x + (y + z) + 1 = (x + (0 + y)) + z + 1 :=
  Monoid.reflect Nat.sig.toAddMonoidSig [1,x,y,z] rfl
