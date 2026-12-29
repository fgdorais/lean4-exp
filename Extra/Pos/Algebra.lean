/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesAlgebraicTheories.Theories
public import Extra.Pos.Basic
public import Extra.Pos.Lemmas

@[expose] public section

open Algebra

protected def Pos.sig : UnitalSemiringSig Pos where
  add := Pos.add
  mul := Pos.mul
  one := Pos.one

namespace Algebra.Notation

scoped instance : OfNat Pos (nat_lit 1) := ⟨Pos.sig.one⟩
scoped instance : Add Pos := ⟨Pos.sig.add⟩
scoped instance : Mul Pos := ⟨Pos.sig.mul⟩

end Algebra.Notation

instance Pos.instUnitalCommSemiring : UnitalCommSemiring Pos.sig where
  add_assoc := Pos.add_assoc
  add_comm := Pos.add_comm
  mul_assoc := Pos.mul_assoc
  mul_comm := Pos.mul_comm
  mul_right_id := Pos.mul_one
  mul_right_distrib := Pos.right_distrib
