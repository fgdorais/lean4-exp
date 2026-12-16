/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Extra.Equiv
public import Extra.Equiv.Fin
public import Extra.Find

@[expose] public section

namespace Fin

class Enum (α : Type _) where
  size : Nat
  enum : Fin size → α
  find : α → Fin size
  enum_eq_iff_find_eq : enum i = x ↔ find x = i

@[simp] theorem Enum.find_enum [Enum α] (i : Fin (Enum.size α)) :
    Enum.find (Enum.enum i) = i := by rw [← enum_eq_iff_find_eq]

@[simp] theorem Enum.enum_find [Enum α] (x : α) :
    Enum.enum (Enum.find x) = x := by rw [enum_eq_iff_find_eq]

@[implicit_reducible]
def Enum.ofEquiv (e : Equiv (Fin n) α) : Enum α where
  size := n
  enum := e.toFun
  find := e.invFun
  enum_eq_iff_find_eq := e.toFun_eq_iff_eq_invFun.trans eq_comm

def Enum.toEquiv (α) [Enum α] : Equiv (Fin (Enum.size α)) α where
  toFun := Enum.enum
  invFun := Enum.find
  left_inv := Enum.find_enum
  right_inv := Enum.enum_find

instance (α) [Enum α] : DecidableEq α :=
  fun x y =>
    if h : Enum.find x = Enum.find y then
      isTrue <| by
        rw [← Enum.enum_eq_iff_find_eq] at h
        rw [← h, Enum.enum_find]
    else
      isFalse <| fun | rfl => h rfl

--instance (α) [Enum α] : Find α := Find.ofEquiv (Enum.toEquiv α)

instance : Enum Empty := .ofEquiv Equiv.equivEmpty

instance : Enum PUnit := .ofEquiv Equiv.equivPUnit

instance : Enum Unit := .ofEquiv Equiv.equivPUnit

instance : Enum Bool := .ofEquiv Equiv.equivBool

instance (n) : Enum (Fin n) := .ofEquiv (.refl _)

instance (α) [Enum α] : Enum (Option α) :=
  .ofEquiv <| Equiv.trans Equiv.equivOption (Option.equiv (Enum.toEquiv α))

instance (α β) [Enum α] [Enum β] : Enum (Sum α β) :=
  .ofEquiv <| Equiv.trans Equiv.equivSum (Sum.equiv (Enum.toEquiv α) (Enum.toEquiv β))

instance (α β) [Enum α] [Enum β] : Enum (Prod α β) :=
  .ofEquiv <| Equiv.trans Equiv.equivProd (Prod.equiv (Enum.toEquiv α) (Enum.toEquiv β))

instance (β : α → Type _) [Enum α] [(x : α) → Enum (β x)] : Enum (Sigma β) :=
  .ofEquiv <| Equiv.trans (Equiv.equivSigma _) (Sigma.equiv (Enum.toEquiv α) (fun x => Enum.toEquiv (β (Enum.enum x))))

instance (β : α → Type _) [Enum α] [(x : α) → Enum (β x)] : Enum ((x : α) → β x) :=
  .ofEquiv <| Equiv.trans (Equiv.equivPi _) (Fun.equiv (Enum.toEquiv α) (fun x => Enum.toEquiv (β (Enum.enum x))))

-- instance (p : α → Prop) [DecidablePred p] [Enum α] : Enum { x // p x } :=
--   .ofEquiv <| Equiv.trans (Equiv.equivSubtype _) (Subtype.equiv (Enum.toEquiv α) spec)
-- where
--   spec := by intros; simp [Enum.toEquiv]

-- instance (s : Setoid α) [DecidableRel s.r] [Enum α] : Enum (Quotient s) :=
--   .ofEquiv <| Equiv.trans (equivQuotient (s.map fun i => Enum.enum i)) (Quotient.equiv (Enum.toEquiv α) spec)
-- where
--   spec := by intros; simp [Enum.toEquiv, HasEquiv.Equiv]; rfl
