import Test262GlobalIdentityNames

/-!
ECMA-262 §19 specifies that the global object has neither Call nor Construct. The operations are otherwise arbitrary. Restore the original mutable intrinsic on the normal finally path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
open Constants (Identity Addresses Site)

open CallSequence (Action Constructors)
open Invocation (Operations)

def target (i : ObjectId) : Action S V := fun h => some (.normal (.object i),h)

theorem refused_new (h : Heap S) (ctor : Constructors S) (blocked : ctor.enabled h i = false) :
    CallSequence.construct ctor h (target i) [] = some (.typeError,h) := by
  change CallSequence.allocate ctor h [] (.object i) = _
  rw [CallSequence.allocate,blocked]
  rfl

theorem refused_call (h : Heap S) (ops : Operations S) (blocked : ops.callable h i = false) :
    CallSequence.dispatch ops h (CallSequence.reference (target i) .undef) [] =
      some (.typeError,h) := by
  exact CallSequence.invalid (target:=⟨.object i,.undef⟩) (t:=h) rfl .done
    (fun _ eq => by cases eq;exact blocked)

inductive Form where
  | call | newWithParens | newWithoutParens
  deriving Lean.ToExpr

def globalObject : Object :=
  ({} : Object).put (varKey "global") (.data .undef true true false)

def unbound : Store := GlobalVisibility.ObjectAt globalObject

def Disabled (form : Form) (h : Store) : Prop :=
  match form with
  | .call => ∀ ops : Operations (Option Text), ops.callable h 0 = false →
      CallSequence.dispatch ops h (CallSequence.reference (target 0) .undef) [] = some (.typeError,h)
  | .newWithParens | .newWithoutParens => ∀ ops : Constructors (Option Text), ops.enabled h 0 = false →
      CallSequence.construct ops h (target 0) [] = some (.typeError,h)

def ordinaryCalls : Operations (Option Text) :=
  ⟨⟨0,fun _ => none,fun s _ _ => s⟩,fun _ _ _ _ => none,fun _ _ => false,
    fun _ _ _ _ => none⟩

def ordinaryNews : Constructors (Option Text) :=
  ⟨fun _ _ => false,fun _ _ _ _ => none⟩

def attempt (f : Form) (h : Store) : Option (Outcome (Option Text) V) :=
  match f with
  | .call => CallSequence.dispatch ordinaryCalls h (CallSequence.reference (target 0) .undef) []
  | .newWithParens | .newWithoutParens =>
    (CallSequence.construct ordinaryNews h (target 0) []).map (Objects.Outcome.map Objects.Value.object)

theorem attempt_fails (f : Form) (h : Store) : attempt f h = some (.typeError,h) := by
  cases f <;> rfl

theorem disabled (form : Form) (strict : Bool) :
    ∃ h, Wrote unbound 0 (varKey "global") ((TopLevel.Goal.script strict).thisValue 0) true false h ∧
      Reads h (ascii "global") (.object 0) ∧ attempt form h = some (.typeError,h) ∧ Disabled form h := by
  have cell : Own unbound 0 (varKey "global") .undef true true false :=
    ⟨globalObject,rfl,Object.own_put _ _ _⟩
  obtain ⟨h,w⟩ := cell.store (.object 0)
  refine ⟨h,w,w.value.load,attempt_fails form h,?_⟩
  cases form with
  | call => exact fun ops => refused_call h ops
  | _ => exact fun ops => refused_new h ops

inductive Intrinsic where
  | object | number
  deriving Lean.ToExpr

def Intrinsic.name : Intrinsic → String
  | .object => "Object"
  | .number => "Number"

def Intrinsic.copy : Intrinsic → String
  | .object => "objBak"
  | .number => "numBak"

def setup (which : Intrinsic) (id : ObjectId) : Store :=
  let original := ({} : Object).put (varKey which.name) (.data (.object id) true false true)
  GlobalVisibility.ObjectAt (original.put (varKey which.copy) (.data .undef true true false))

theorem editable (which : Intrinsic) (id : ObjectId) :
    Constants.siteAt ["this"] which.name = some ⟨.global,.reference (.intrinsic which.name),true⟩ ∧
    Own (setup which id) 0 (varKey which.name) (.object id) true false true ∧
    Own (setup which id) 0 (varKey which.copy) .undef true true false ∧
    varKey which.name ≠ varKey which.copy := by
  cases which <;> exact ⟨rfl,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,by decide +kernel⟩

theorem backed_up (which : Intrinsic) (id : ObjectId) (rhs : V) :
    ∃ h, Restored (setup which id) 0 (varKey which.name) (varKey which.copy) (.object id) rhs h := by
  obtain ⟨_,source,backup,ne⟩ := editable which id
  exact restore source backup ne rhs

end JsProof.Test262.GlobalIdentity
