import Test262TypedSetPrimitiveRead

/-!
Classify only normal completion or the abrupt ToObject step.
Evaluation never reads the expected result. A mismatch on a successful
execution is independent of running out of fuel or rejecting syntax.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

def Task.context (a : Task) : Context := ⟨target,a.source,a.offset⟩

def Task.run (a : Task) (k : Family) :=
  TypedArrays.Transfer.run a.context (ops k a.before.length) 32 initial .start

def Task.observe (a : Task) (z : End State) : Option Result := do
  guard (decide (z.heap.extra.detached = false))
  match z.phase,z.status with
  | .result,.normal =>
    guard (decide (prototype a.source ≠ none ∧ z.heap.extra.data.boxed = some (initial.nodes.length,a.source)))
    return .cells (image a.before z.heap.extra.edits)
  | .box,.typeError =>
    guard (decide (a.source = .undef ∨ a.source = .primitive .null))
    guard (decide (z.heap.extra.data.boxed = none ∧ z.heap.extra.edits = []))
    return .typeError
  | _,_ => none

def Task.actual (a : Task) (k : Family) : Option Result := do
  let z ← a.run k
  guard (TypedSetStore.admitted k a.before z.heap.extra.edits)
  a.observe z

structure Realized (k : Family) (a : Task) (z : End State) (e : Element) (f : Factory) : Prop where
  layout : Representative (ops k a.before.length) a.before.length e f
  bytes : Concrete a.before z.heap.extra.edits e f

inductive All (k : Family) (a : Task) (z : End State) (half : Bool) : List Factory → Prop where
  | done : All k a z half []
  | next : Visits (Realized k a z · f) (k.elements half) →
      All k a z half fs → All k a z half (f::fs)

structure OutcomeOf (k : Family) (a : Task) (answer : Result) (z : End State) : Prop where
  machine : Runs a.context (ops k a.before.length) initial .start z
  result : a.observe z = some answer
  complete : ∀ flags : Features, ∀ half, All k a z half (factories .mutable flags)

def Executes (k : Family) (a : Task) (answer : Result) :=
  ∃ z, OutcomeOf k a answer z

variable {k : Family} {a : Task} {x y : Result} {z : End State}

theorem realized (single : k ≠ .all)
    (ready : TypedSetStore.admitted k a.before z.heap.extra.edits = true)
    {e : Element} {f : Factory} {flags : Features} {half : Bool}
    (seen : e ∈ k.elements half) (choice : f ∈ factories .mutable flags) :
    Realized k a z e f := by
  have ok := TypedSetStore.concrete ready seen choice
  exact ⟨represented some single seen ok.length,ok⟩

theorem executed (single : k ≠ .all) (hit : a.actual k = some x) : Executes k a x := by
  obtain ⟨z,run,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨_,test,claim⟩ := Assign.bind_some_iff.mp rest
  have ready := guarded test
  refine ⟨z,TypedArrays.Transfer.sound (n:=32) run,claim,fun flags half => ?_⟩
  have every : ∀ fs, (∀ f ∈ fs, f ∈ factories .mutable flags) → All k a z half fs := by
    intro fs valid
    induction fs with
    | nil => exact .done
    | cons f fs ih =>
      refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun _ hit => valid _ (.tail _ hit))
      exact fun _ seen => realized single ready seen (valid f (.head _))
  exact every _ (fun _ hit => hit)

theorem Executes.unique (left : Executes k a x) (right : Executes k a y) : x = y := by
  obtain ⟨_,u⟩ := left
  obtain ⟨_,v⟩ := right
  have id := u.machine.unique v.machine
  exact Option.some.inj (u.result.symm.trans ((congrArg a.observe id).trans v.result))

theorem OutcomeOf.returned {xs : Column} (run : OutcomeOf k a (.cells xs) z) :
    z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.detached = false ∧
    z.heap.extra.data.boxed = some (initial.nodes.length,a.source) ∧
    image a.before z.heap.extra.edits = xs := by
  obtain ⟨_,live,out⟩ := Assign.bind_some_iff.mp run.result
  have valid := of_decide_eq_true (guarded live)
  split at out
  · obtain ⟨_,ready,claim⟩ := Assign.bind_some_iff.mp out
    cases claim
    exact ⟨by assumption,by assumption,valid,(of_decide_eq_true (guarded ready)).2,rfl⟩
  · obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp out
    obtain ⟨_,_,bad⟩ := Assign.bind_some_iff.mp rest
    cases bad
  cases out
theorem OutcomeOf.rejected (run : OutcomeOf k a .typeError z) :
    z.phase = .box ∧ z.status = .typeError ∧
    (a.source = .undef ∨ a.source = .primitive .null) ∧
    z.heap.extra.data.boxed = none ∧ z.heap.extra.edits = [] := by
  obtain ⟨_,_,out⟩ := Assign.bind_some_iff.mp run.result
  split at out
  · obtain ⟨_,_,bad⟩ := Assign.bind_some_iff.mp out
    cases bad
  · obtain ⟨_,src,rest⟩ := Assign.bind_some_iff.mp out
    obtain ⟨_,noWrites,_⟩ := Assign.bind_some_iff.mp rest
    exact ⟨by assumption,by assumption,of_decide_eq_true (guarded src),
      of_decide_eq_true (guarded noWrites)⟩
  cases out

end JsProof.Test262.TypedSetPrimitive
