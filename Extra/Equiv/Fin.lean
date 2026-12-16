/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv.Basic

@[expose] public section

namespace Equiv

def equivEmpty : Equiv (Fin 0) Empty where
  toFun := Fin.decodeEmpty
  invFun := Fin.encodeEmpty
  left_inv _ := by simp
  right_inv _ := by simp

def equivPUnit : Equiv (Fin 1) PUnit where
  toFun := Fin.decodePUnit
  invFun := Fin.encodePUnit
  left_inv _ := by simp
  right_inv _ := by simp

def equivBool : Equiv (Fin 2) Bool where
  toFun := Fin.decodeBool
  invFun := Fin.encodeBool
  left_inv _ := by simp
  right_inv _ := by simp

def equivOrdering : Equiv (Fin 3) Ordering where
  toFun := Fin.decodeOrdering
  invFun := Fin.encodeOrdering
  left_inv _ := by simp
  right_inv _ := by simp

def equivOption : Equiv (Fin (n+1)) (Option (Fin n)) where
  toFun x := Fin.decodeOption x
  invFun x := Fin.encodeOption x
  left_inv _ := by simp
  right_inv _ := by simp

def equivSum : Equiv (Fin (n+m)) (Sum (Fin n) (Fin m)) where
  toFun x := Fin.decodeSum x
  invFun x := Fin.encodeSum x
  left_inv _ := by simp
  right_inv _ := by simp

def equivProd : Equiv (Fin (n*m)) (Fin n × Fin m) where
  toFun x := Fin.decodeProd x
  invFun x := Fin.encodeProd x
  left_inv _ := by simp
  right_inv _ := by simp

def equivFun : Equiv (Fin (n^m)) (Fin m → Fin n) where
  toFun x := Fin.decodeFun x
  invFun x := Fin.encodeFun x
  left_inv _ := by simp
  right_inv _ := by simp

def equivSigma (f : Fin n → Nat) : Equiv (Fin (Fin.sum f)) ((i : Fin n) × Fin (f i)) where
  toFun x := Fin.decodeSigma f x
  invFun x := Fin.encodeSigma f x
  left_inv _ := by simp
  right_inv _ := by simp

def equivPi (f : Fin n → Nat) : Equiv (Fin (Fin.prod f)) ((i : Fin n) → Fin (f i)) where
  toFun x := Fin.decodePi f x
  invFun x := Fin.encodePi f x
  left_inv _ := by simp
  right_inv _ := by simp

def equivSubtype (P : Fin n → Prop) [DecidablePred P] : Equiv (Fin (Fin.countP (P ·))) { i : Fin n // P i} where
  toFun x := Fin.decodeSubtype P x
  invFun x := Fin.encodeSubtype P x
  left_inv _ := by simp
  right_inv _ := by simp
