import Test262DeleteFinalRead

/-!
A fresh object retains its neighboring accessor after x is deleted.
PreventExtensions then closes the object. Set returns false, so the
strict assignment throws before the callback can return.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteFinal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Deletion.StrictLoop

namespace Prevent
def getter := AssignmentVariable.initial.nodes.length
def receiver := getter + 1

def property := Descriptor.accessor (some getter) none true true
def target (x : Nat) : Object := {
  prototype := some ObjectBox.Brand.ordinary.prototype
  properties := [(key "x",.fresh (num x)),(key "y",property)]
}
def after (x : Nat) := (target x).erase (key "x")

def fresh (x y : Nat) : World :=
  let h := AssignmentVariable.initial
  let (i,t) := h.allocate (ObjectBox.functionObject 0)
  let t := {t with extra := {t.extra with functions := (i,num y)::t.extra.functions}}
  (t.allocate (target x)).2

def init (strict : Bool) (x y : Nat) : Option World := do
  let h ← AssignmentVariable.declare (fresh x y) "a"
  DeleteOrdinary.setVar strict h "a" (.object receiver)

def delete (strict : Bool) (h : World) :=
  DeleteOrdinary.Ref.run strict scope (.member "a" (str "x")) h

def prevent (strict : Bool) (h : World) : Option (Outcome State Bool) := do
  let (.normal (.object id),t) ← AssignmentVariable.read strict "a" h | none
  Integrity.ordinary.prevent t id

def assign (strict : Bool) (n : Nat) (h : World) :=
  Target.assign strict (constant (num n)) (.member "a" (str "x")) h

def run (strict : Bool) (x y n : Nat) : Option World := do
  let h ← init strict x y
  let (.normal true,t) ← delete strict h | none
  let (.normal true,u) ← prevent strict t | none
  let (.typeError,z) ← assign strict n u | none
  return z

def Verified (strict : Bool) (x y n : Nat) : Prop :=
  strict = true ∧ ∃ h t u, init strict x y = some h ∧ h.node receiver = some (target x) ∧
    Deletion.Removed h receiver (key "x") (.normal true,t) ∧
    delete strict h = some (.normal true,t) ∧ t.node receiver = some (after x) ∧
    prevent strict t = some (.normal true,u) ∧ u.node receiver = some (Integrity.close (after x)) ∧
    (Integrity.close (after x)).own (key "x") = none ∧
    (Integrity.close (after x)).own (key "y") = some property ∧
    Objects.Set CompoundAccess.plain.calls u receiver (key "x") (num n) (.object receiver)
      u.nodes.length (.normal false,u) ∧
    assign strict n u = some (.typeError,u) ∧ run strict x y n = some u

set_option maxHeartbeats 1800000

theorem verified (x y n : Nat) : Verified true x y n := by
  refine ⟨rfl,_,_,_,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  · exact Deletion.remove_iff.mp rfl
  · exact Objects.set_iff.mpr rfl

theorem sloppy (x y n : Nat) : run false x y n = none := rfl

theorem checked (strict : Bool) (x y n : Nat) :
    (run strict x y n).isSome = true ↔ Verified strict x y n := by
  cases strict with
  | false =>
    rw [sloppy]
    constructor
    · intro bad;cases bad
    · intro bad;cases bad.1
  | true => exact ⟨fun _ => verified x y n,fun _ => rfl⟩
end Prevent
end JsProof.Test262.DeleteFinal
