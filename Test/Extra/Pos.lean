/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesAlgebraicTheories.Reflection.Semigroup
import Extra.Pos

open Algebra

open Notation in
example (x y z : Pos) : 1 + (x + y) + (z + y) = (1 + x + (y + z)) + y :=
  Semigroup.reflect Pos.sig.toAddSemigroupSig [1,x,y,z] rfl
