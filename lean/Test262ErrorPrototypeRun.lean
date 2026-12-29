import Test262ErrorPrototypeInstance

/-!
A separate predicate pins use of propertyHelper.js. Its own failed delete and the explicit source delete have the same ordinary internal result. Only the latter reaches the strict operator's TypeError branch in the original Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorPrototype
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData create)
open ErrorFamily (Family)

inductive Program where
  | remove (expect : Bool)
  | assign
  | own
  | loop (expected : Nat)
  | parent
  | invoke
  | objectTag (value : Text)
  | ctor (a b : Text)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .remove _ | .assign => true
  | _ => false

def h := ErrorFamily.initial
def ctor := Family.error.ctor
def protoId := Family.error.proto

def Deleted (strict expected : Bool) :=
  Fixed h ctor (.object protoId) ∧
  Deletion.Removed h ctor prototype (.normal false,h) ∧
  (Deletion.remove h ctor prototype).map (Deletion.enforce strict) =
    some (if strict then .typeError else .normal expected,h) ∧
  ∀ call, Get call h ctor prototype (.object ctor) 1 (.normal (.object protoId),h)

theorem delete_iff : (∀ strict, Deleted strict b) ↔ b = false := by
  constructor
  · intro seen
    have actual := (seen false).2.2.1
    have status := ((fixed .error).keeps false).2
    change (Deletion.remove h ctor prototype).map (Deletion.enforce false) =
      some (.normal b,h) at actual
    change (Deletion.remove h ctor prototype).map (Deletion.enforce false) =
      some (.normal false,h) at status
    cases actual.symm.trans status
    rfl
  · rintro rfl strict
    exact ⟨fixed _,((fixed .error).keeps strict).1,((fixed .error).keeps strict).2,(fixed .error).get⟩

def Assigned :=
  Fixed h ctor (.object protoId) ∧
  ∀ call trial, Objects.Set call h ctor prototype trial (.object ctor) 1 (.normal false,h) ∧
    Get call h ctor prototype (.object ctor) 1 (.normal (.object protoId),h)

def Evidence : Program → Prop
  | .remove b => ∀ strict, Deleted strict b
  | .assign => Assigned
  | .own => Fixed h ctor (.object protoId)
  | .loop n => enumClaim n
  | .parent => ∀ call, Lineage.isPrototypeOf (tags call).realm base (.object 0) (.object 1) =
      some (.normal true,base)
  | .invoke => Get ErrorRender.noGetters base 4 prototype (.object 4) 1 (.normal (.object 1),base) ∧
      ErrorFamily.initialRole protoId = .prototype ∧
      dispatch (ErrorFamily.initialRole protoId) h = some (.typeError,h)
  | .objectTag v => ObjectTag v
  | .ctor a b => Constructor a b

def passes : Program → Bool
  | .remove b => decide (b = false)
  | .loop n => decide (n = 0)
  | .objectTag v => decide (v = ascii "[object Object]")
  | .ctor a b => decide (a = ascii "[object Error]" ∧ b = ascii "[object Error]")
  | _ => true

theorem complete {p : Program} : passes p = true ↔ Evidence p := by
  cases p with
  | remove b => exact decide_eq_true_iff.trans delete_iff.symm
  | assign => exact ⟨fun _ => ⟨fixed .error,(fixed .error).refuses⟩,fun _ => rfl⟩
  | own => exact ⟨fun _ => fixed .error,fun _ => rfl⟩
  | loop n =>
    change decide (n = 0) = true ↔ enumClaim n
    exact decide_eq_true_iff.trans ⟨fun e => e.symm ▸ enumerated,enum_zero⟩
  | parent => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | invoke => exact ⟨fun _ => no_call .error,fun _ => rfl⟩
  | objectTag s => exact decide_eq_true_iff.trans tag_object_iff.symm
  | ctor a b => exact decide_eq_true_iff.trans constructor_iff.symm

def approved (helper : Bool) (p : Program) := decide (p.helper = helper) && passes p
def Observed (helper : Bool) (p : Program) := p.helper = helper ∧ Evidence p
theorem approved_iff {p : Program} : approved helper p = true ↔ Observed helper p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,complete]
  rfl

end JsProof.Test262.ErrorPrototype
