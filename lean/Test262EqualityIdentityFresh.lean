import Test262EqualityIdentityOperator

/-!
ECMA-262 16th edition §§7.1.18, 20.1.1.1, 20.3.1.1, 21.1.1.1 and 22.1.1.1. Intrinsic constructor arguments already have the matching primitive type, so the conversion preserves the argument. The wrapper path and the corresponding Object constructor use the same fresh allocation and internal data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityIdentity
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object SymbolId)
open AnnexProperty (allowed permit)

open ObjectBox (World realm)
open Objects.Boxing (New Boxable)

inductive Scalar where
  | boolean (b : Bool)
  | number (n : Nat)
  | negativeZero
  | string (s : Text)
  deriving Lean.ToExpr

def Scalar.value : Scalar → V
  | .boolean b => flag b
  | .number n => num n
  | .negativeZero => .primitive (.number Number.negZero)
  | .string s => .primitive (.text s)

def Scalar.valid : Scalar → Bool
  | .string s => decide (s.length ≤ 4294967295) && s.all (fun u => u < 65536)
  | _ => true

theorem Scalar.can_box (ok : p.valid = true) : Boxable (Scalar.value p) := by
  cases p with
  | string s =>
    rw [Scalar.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok
  | _ => exact True.intro

inductive Constructor where
  | empty
  | ordinary (p : Scalar)
  | intrinsic (p : Scalar)
  deriving Lean.ToExpr

def Constructor.input : Constructor → V
  | .empty => .undef
  | .ordinary p | .intrinsic p => p.value

def Constructor.valid : Constructor → Bool
  | .empty => true
  | .ordinary p | .intrinsic p => p.valid

def build (h : World) (ctor : Constructor) : Option (ObjectId × World) := do
  guard ctor.valid
  let r ← Objects.Boxing.run realm h .construct ctor.input
  let .normal i := r.result | none
  pure (i,r.heap)

def Built (h : World) (ctor : Constructor) (out : ObjectId × World) :=
  ctor.valid = true ∧ ∃ requests, Objects.Boxing.Executes realm h .construct ctor.input
    ⟨.normal out.1,out.2,requests⟩

theorem build_iff : build h c = some out ↔ Built h c out := by
  constructor
  · intro ok
    obtain ⟨_,valid,rest⟩ := unpack ok
    obtain ⟨⟨result,t,ops⟩,ran,last⟩ := unpack rest
    cases result with
    | throwValue | typeError => cases last
    | normal i =>
      cases last
      exact ⟨allowed valid,ops,Objects.Boxing.run_iff.mp ran⟩
  · rintro ⟨valid,ops,ran⟩
    exact repack (permit valid) (repack (Objects.Boxing.run_iff.mpr ran) rfl)

theorem wrapped (ok : Built h c out) (supported : Boxable c.input) :
    ∃ obj, New h obj out.1 out.2 ∧ out.2.extra = ObjectBox.remember h.extra out.1 c.input := by
  obtain ⟨_,_,_,_,made,allocated,data⟩ :=
    Objects.Boxing.wrapped (mode := .construct) realm h supported True.intro
  obtain ⟨_,_,hit⟩ := ok
  have eq := Option.some.inj ((Objects.Boxing.run_iff.mpr hit).symm.trans made)
  cases eq
  exact ⟨_,allocated,data⟩

theorem fresh (ok : Built h c out) : ∃ obj, New h obj out.1 out.2 := by
  cases c with
  | empty =>
    rw [← build_iff] at ok
    cases ok
    exact ⟨_,(Objects.Boxing.allocated_new h realm.objectPrototype).1⟩
  | ordinary p | intrinsic p =>
    obtain ⟨obj,created,_⟩ := wrapped ok (Scalar.can_box (p := p) ok.1)
    exact ⟨obj,created⟩

theorem same_input (h : World) (p : Scalar) :
    build h (.ordinary p) = build h (.intrinsic p) := rfl

theorem fresh_pair (first : Built h a (i,t)) (second : Built t b (j,u))
    (op : Operator) : Evaluates op (.object i) (.object j) op.negative := by
  obtain ⟨_,left⟩ := fresh first
  obtain ⟨_,right⟩ := fresh second
  exact object_iff.mpr (distinct op (Objects.Boxing.fresh_twice left right))

theorem signed_zero (h : World) :
    ∃ i t j u, Built h (.ordinary (.number 0)) (i,t) ∧
      Built t (.ordinary .negativeZero) (j,u) ∧ i ≠ j ∧
      t.extra = ObjectBox.remember h.extra i (num 0) ∧
      u.extra = ObjectBox.remember t.extra j (.primitive (.number Number.negZero)) := by
  obtain ⟨_,i,t,_,first,left,pos⟩ := Objects.Boxing.wrapped (mode := .construct) realm h
    (v := num 0) True.intro True.intro
  obtain ⟨_,j,u,_,second,right,neg⟩ := Objects.Boxing.wrapped (mode := .construct) realm t
    (v := .primitive (.number Number.negZero)) True.intro True.intro
  exact ⟨i,t,j,u,⟨rfl,_,Objects.Boxing.run_iff.mp first⟩,
    ⟨rfl,_,Objects.Boxing.run_iff.mp second⟩,Objects.Boxing.fresh_twice left right,pos,neg⟩

end JsProof.Test262.EqualityIdentity
