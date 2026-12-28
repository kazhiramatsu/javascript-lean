import Test262ArrowCaptureDispatch

/-!
Two calls to the same ordinary function produce distinct lexical arrows.
Receiver conversion for a bare call depends on strictness, but new.target
is undefined in either case. Only the constructor call takes the inner
increment branch. All counters are guarded within exact binary64 range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

namespace Target
open Objects.ArrayCallback (BindsThis)

def noBox : Objects.Assign.Boxing Memory := fun _ _ => none

def firstHome (strict : Bool) : Home :=
  ⟨if strict then .undef else .object globalId,none⟩

theorem call_this (h : Store) (strict : Bool) :
    BindsThis noBox globalId h strict .undef (firstHome strict).receiver h := by
  cases strict with
  | false => exact .undef
  | true => exact .exactValue

def bump (h : Store) (seen : Bool) : Store :=
  let mem := h.extra
  let t := if seen then {mem with constructed := mem.constructed + 1} else mem
  {h with extra := {t with calls := t.calls + 1}}

def body (owner : Home) (h : Store) : Option Store := do
  let (_,t) := h.allocate arrow
  let value ← (closure owner .target).invoke .undef []
  guard (h.extra.calls < 2 ∧ h.extra.constructed < 2)
  pure (bump t (!GeneratorMeta.strict value .undef))

theorem observed (owner : Home) :
    (!GeneratorMeta.strict owner.target .undef) = owner.newTarget.isSome := by
  obtain ⟨r,target⟩ := owner
  cases target <;> rfl

theorem body_effect (h : Store) (owner : Home)
    (room : h.extra.calls < 2 ∧ h.extra.constructed < 2) :
    body owner h = some (bump (h.allocate arrow).2 owner.newTarget.isSome) := by
  refine repack (new_target (.function owner []) "_" .undef []) (repack (permit room) ?_)
  exact congrArg (fun b => some (bump (h.allocate arrow).2 b)) (observed owner)

def viaCall (strict : Bool) : Option Store := do
  let (v,t) ← bindThis noBox globalId strict (prepare false) .undef
  body ⟨v,none⟩ t

def viaNew : FunctionNew.Base.Body Memory := fun receiver h => do
  let z ← body ⟨.object receiver,some constructorId⟩ h
  pure (.normal .undef,z)

def second (h : Store) := FunctionNew.Base.construct deny viaNew 0 constructorId 2 h

def run (strict : Bool) : Option (Nat × Nat) := do
  let t ← viaCall strict
  let (.normal (.object _),u) ← second t | none
  pure (u.extra.calls,u.extra.constructed)

def middle := bump ((prepare false).allocate arrow).2 false

def final := bump ((middle.allocate receiverObject).2.allocate arrow).2 true

theorem call_step (strict : Bool) :
    viaCall strict = some middle ∧ middle.extra.calls = 1 ∧ middle.extra.constructed = 0 := by
  cases strict <;> exact ⟨rfl,rfl,rfl⟩

theorem new_step :
    FunctionNew.Base.Constructed deny viaNew 0 constructorId 2 middle (.normal (.object 9),final) ∧
    final.extra.calls = 2 ∧ final.extra.constructed = 1 ∧
    middle.node 8 = some arrow ∧ final.node 8 = some arrow ∧
    final.node 9 = some receiverObject ∧ final.node 10 = some arrow :=
  ⟨FunctionNew.Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem counted (strict : Bool) : run strict = some (2,1) :=
  repack (call_step strict).1 (repack (FunctionNew.Base.construct_iff.mpr new_step.1) rfl)
end Target

end JsProof.Test262.ArrowCapture
