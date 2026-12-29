import Test262ReferenceFieldsState
import Test262ReferenceUpdateGetter
import ObjectCallbackFrames

/-!
Calls share the global variable record. Local parameter mutation and updates to a captured global have distinct storage and effects. The receiver distinction is preserved even when a closure does not inspect this.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceCounter
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)

open ReferenceUpdate (lexical op)
open Compound.ArithmeticNumber (sum)
open FunctionReturn (enter Frame)
open ArrayCallback (bindThis BindsThis bindThis_iff)

/-- Both cached additions reduce against executable binary64 addition. -/
theorem doubled : sum (.ofNat 1) (.ofNat 1) = some (.ofNat 2) := by decide +kernel

def add (x y : Values.Number) :=
  if x = .ofNat 1 ∧ y = .ofNat 1 then some (.ofNat 2)
  else ReferenceUpdate.Getter.quick x y

theorem add_eq (x y) : add x y = sum x y := by
  rw [add]
  split
  · rename_i same
    obtain ⟨rfl,rfl⟩ := same
    exact doubled.symm
  · exact ReferenceUpdate.Getter.quick_eq x y

theorem adjust_eq (v : V) :
    Objects.Update.adjust add .inc v = Objects.Update.adjust sum .inc v := by
  cases v with
  | primitive p => cases p <;> first | rfl | simp only [Objects.Update.adjust,add_eq]
  | _ => rfl

def actions (strict : Bool) (x : String) := {lexical strict x with sum := add}

def increment (strict : Bool) (x : String) (h : World) : Option (V × World) := do
  let (.normal v,t) ← Objects.Update.run (actions strict x) (op .after) h | none
  pure (v,t)

/-- A successful step uses the lexical reference for both GetValue and PutValue.
The expression returns the old numeric value. -/
theorem increment_iff {strict x h v t} : increment strict x h = some (v,t) ↔
    Objects.Update.Executes (lexical strict x) (op .after) h (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨result,w⟩,exec,ok⟩ := unpack ok
    cases result <;> cases ok
    obtain ⟨i,a,r,y,b,old,s,next,lhs,right,cast,adjust,write,eq⟩ :=
      Objects.Update.normal_iff.mp (Objects.Update.run_iff.mp exec)
    refine Objects.Update.normal_iff.mpr ⟨i,a,r,y,b,old,s,next,lhs,right,cast,?_,write,eq⟩
    exact (adjust_eq old).symm.trans adjust
  · intro ok
    obtain ⟨i,a,r,y,b,old,s,next,lhs,right,cast,adjust,write,eq⟩ :=
      Objects.Update.normal_iff.mp ok
    have exec : Objects.Update.Executes (actions strict x) (op .after) h (.normal v,t) := by
      refine Objects.Update.normal_iff.mpr ⟨i,a,r,y,b,old,s,next,lhs,right,cast,?_,write,eq⟩
      exact (adjust_eq old).trans adjust
    exact repack (Objects.Update.run_iff.mpr exec) rfl

/-- The entry projection keeps parameter aliasing through the arguments object.
The update to first never mutates second or the caller's world. -/
def parameters (strict : Bool) (a b : V) : Option Frame := do
  let f := enter strict ["first","second"] [a,b]
  let .primitive (.number x) ← f.get "first" | none
  let .primitive (.number y) ← f.get "second" | none
  let n ← add x y
  pure (f.assign "first" (.primitive (.number n)))

theorem passed_by_value (strict : Bool) (x y : Values.Number) :
    let a : V := .primitive (.number x)
    let b : V := .primitive (.number y)
    ∀ f, parameters strict a b = some f ↔
      ∃ n, sum x y = some n ∧
        f = (enter strict ["first","second"] [a,b]).assign "first" (.primitive (.number n)) ∧
        f.get "second" = some b ∧ f.argument 1 = b ∧
        f.argument 0 = (if strict then a else .primitive (.number n)) := by
  intro a b f
  change (do
    let n ← add x y
    pure ((enter strict ["first","second"] [a,b]).assign "first" (.primitive (.number n)))) =
    some f ↔ _
  rw [add_eq]
  constructor
  · intro ok
    obtain ⟨n,eq,same⟩ := unpack ok
    cases same
    refine ⟨n,eq,rfl,rfl,?_,?_⟩ <;> cases strict <;> rfl
  · rintro ⟨n,eq,rfl,_⟩
    exact repack eq rfl

def rejectBox : Assign.Boxing Unit := fun _ _ => none

theorem receivers (strict : Bool) (h : World) (i : ObjectId) :
    BindsThis rejectBox 0 h strict (.object i) (.object i) h ∧
    BindsThis rejectBox 0 h strict .undef (if strict then .undef else .object 0) h := by
  cases strict <;> exact ⟨bindThis_iff.mp rfl,bindThis_iff.mp rfl⟩

end JsProof.Test262.ReferenceCounter
