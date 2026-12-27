import Test262DynamicStreamsStream
import Test262DynamicStreamsLoop

/-!
The yielded scalar or namespace is read only from a fulfilled, non-done iterator result. The last request must reject and supply the catch variable. The direct loop checks its retained array and exact rejection reason. The two final harness forms differ in Script result and in the argument list passed to $DONE.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Values
open Async (Outcome)
open AsyncGeneratorQueue (Response)
open Objects.Assign (bind_some_iff)

-- A client awaits each request promise once, in source order. The
-- iterator result is the one created by that exact response.
def observe (r : Response) (id : Nat) (early : Bool) : Option Response := do
  match ← awaitResult .consume early (r.result id) with
  | .rejected e => return .reject e
  | .fulfilled (.object ref) =>
    guard (ref = 2*id+2)
    let .item v done := r | none
    return .item v done
  | _ => none

theorem observed (r : Response) (id : Nat) (early : Bool) : observe r id early = some r := by
  unfold observe
  refine bind_some_iff.mpr ⟨_,awaited (r.supported id) .consume early,?_⟩
  cases r with
  | reject => rfl
  | item =>
    dsimp only [Response.result]
    rw [guard,ite_eq_left rfl]; rfl

def value (x : Results) (mode : Producer) : Response → Option Datum
  | .item v false =>
    match mode,v with
    | .loop,.scalar data => some data
    | .direct,_ | .explicit,_ => field x v
    | _,_ => none
  | _ => none

def watch (x : Results) (mode : Producer) (s : Stream) (early : Timing) : Option Results := do
  let a ← observe (← s.buffer.find 0) 0 early.first
  let first ← value x mode a
  let b ← observe (← s.buffer.find 1) 1 early.second
  let second ← value x mode b
  let .reject (.scalar (.text reason)) ← observe (← s.buffer.find 2) 2 early.last | none
  return ⟨first,second,reason⟩

theorem watched (x : Results) (mode : Producer) (early : Timing) :
    watch x mode (complete x mode) early = some x := by
  unfold watch
  refine bind_some_iff.mpr ⟨expected x mode .first,rfl,?_⟩
  refine bind_some_iff.mpr ⟨_,observed _ _ _,?_⟩
  refine bind_some_iff.mpr ⟨x.first,by cases mode <;> rfl,?_⟩
  refine bind_some_iff.mpr ⟨expected x mode .second,rfl,?_⟩
  refine bind_some_iff.mpr ⟨_,observed _ _ _,?_⟩
  refine bind_some_iff.mpr ⟨x.second,by cases mode <;> rfl,?_⟩
  refine bind_some_iff.mpr ⟨.reject x.error,rfl,?_⟩
  exact bind_some_iff.mpr ⟨_,observed _ _ _,rfl⟩

def checks (x y : Results) : Bool :=
  Harness.same x.first y.first && Harness.same x.second y.second &&
    Harness.same (.text x.reason) (.text y.reason)

theorem matched (x y : Results) : checks x y = true ↔ x = y := by
  rw [checks,Bool.and_eq_true,Bool.and_eq_true,Harness.same_iff,Harness.same_iff,
    Harness.same_iff]
  constructor
  · rintro ⟨⟨first,second⟩,why⟩
    cases x; cases y; dsimp only at first second why
    cases first; cases second; cases why; rfl
  · rintro rfl
    exact ⟨⟨rfl,rfl⟩,rfl⟩

def inspect (x : Results) (mode : Producer) (s : Schedule) (wanted : Results) : Option Bool := do
  let active ← run x mode s.loader
  let values ← watch x mode active s.consumer
  return checks values wanted

theorem inspection (x : Results) (mode : Producer) (s : Schedule) (wanted : Results) :
    inspect x mode s wanted = some true ↔ x = wanted := by
  rw [inspect,(finished x mode s.loader).1,Option.bind_eq_bind,Option.bind_some,watched,
    Option.bind_eq_bind,Option.bind_some]
  exact ⟨fun h => (matched x wanted).mp (Option.some.inj h),
    fun eq => congrArg some ((matched _ _).mpr eq)⟩

-- The assertion helper is a two-element SameValue comparison with
-- an exact length check. Fulfillment would take the throwing branch.
def rejectionHandler (x : Results) (unexpected : Text) (exit : Exit) : Option Outcome := do
  match ← awaitResult .returned false exit.completion with
  | .fulfilled _ => return .rejected (.scalar (.text unexpected))
  | .rejected reason =>
    let [a,b] := exit.output | none
    let array := Harness.same a x.first && Harness.same b x.second
    return if array && reason.same x.error then ModuleDynamic.returned
      else ModuleDynamic.assertionFailed

theorem handled (x : Results) (unexpected : Text) :
    rejectionHandler x unexpected (stopped x) = some ModuleDynamic.returned := by
  have a := (Harness.same_iff x.first x.first).mpr rfl
  have b := (Harness.same_iff x.second x.second).mpr rfl
  have e := (Async.Value.same_iff x.error x.error).mpr rfl
  unfold rejectionHandler
  refine bind_some_iff.mpr ⟨_,awaited (r := .rejected x.error) rfl _ _,?_⟩
  dsimp only [stopped]
  rw [a,b,e]; rfl

structure Notice where
  result : Async.Value
  calls : List (List Async.Value)
  deriving Repr

def finish (helper : Bool) (r : Outcome) : Option Notice := do
  let v ← awaitResult .notify false r
  let args := match v with
    | .fulfilled value => if helper then [] else [value]
    | .rejected reason => [reason]
  return ⟨if helper then .scalar .undef else .promise 2,[args]⟩

theorem direct_notice : finish false ModuleDynamic.returned =
    some ⟨.promise 2,[[.scalar .undef]]⟩ := rfl

theorem helper_notice : finish true ModuleDynamic.returned =
    some ⟨.scalar .undef,[[]]⟩ := rfl

theorem failed_notice (helper : Bool) (e : Async.Value) :
    finish helper (.rejected e) =
      some ⟨if helper then .scalar .undef else .promise 2,[[e]]⟩ := rfl

end JsProof.Test262.DynamicStreams
