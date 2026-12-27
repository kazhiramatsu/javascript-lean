import Test262AsyncPromiseTryArguments

/-!
The executable invocation and relational decomposition both expose the order of allocation, synchronous call and shared resolving function. Callback exceptions are values passed to rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open PromiseMethod (World Segment Pair)
open Async (Outcome)

def test (s : World) (ok : Bool) : Outcome × World :=
  if ok then (Async.unitResult,s.check true) else PromiseMethod.failed s

def callback (s : World) (args : List Async.Value) : Body → Outcome × World
  | .exit abrupt v => (Async.outcome abrupt v,s)
  | .raiseTest => (.rejected (.testError s.nextObject),{ s with nextObject := s.nextObject+1 })
  | .arguments expected => test s (checkArgs args expected)

def call (s : World) (args : List Async.Value) (body : Body) :=
  callback (s.log (.argumentCount args.length)) args body

def invoke (s : World) (family : Family) (args : List Async.Value) (body : Body) :
    Option (Invocation × World) := do
  let cap := s.fresh
  let (r,t) := call s.allocate args body
  let u ← t.attempt cap r
  return (⟨cap,family,Async.undef,args,r⟩,u)

def Performed (s : World) (family : Family) (args : List Async.Value) (body : Body)
    (x : Invocation) (u : World) : Prop :=
  ∃ t, call s.allocate args body = (x.returned,t) ∧ x.cap = s.fresh ∧
    x.family = family ∧ x.receiver = Async.undef ∧ x.args = args ∧
    t.attempt x.cap x.returned = some u

theorem invoke_iff {s u : World} {family : Family} {args : List Async.Value}
    {body : Body} {x : Invocation} :
    invoke s family args body = some (x,u) ↔ Performed s family args body x u := by
  unfold invoke
  constructor
  · intro ok
    cases result : call s.allocate args body with
    | mk r t =>
      rw [result] at ok
      obtain ⟨_,attempt,ok⟩ := Async.bind_some ok
      cases ok
      exact ⟨t,result,rfl,rfl,rfl,rfl,attempt⟩
  · cases x
    rintro ⟨t,body,rfl,rfl,rfl,rfl,attempt⟩
    rw [body]
    dsimp only at attempt ⊢
    rw [attempt]
    rfl

theorem test_segment (w : World) (b : Bool) : Segment w (test w b).2 := by
  cases b with
  | true => exact Segment.check w true
  | false => exact (Segment.check w false).trans (Segment.object _)

theorem callback_segment (s : World) (args : List Async.Value) (body : Body) :
    Segment s (callback s args body).2 := by
  cases body with
  | exit => exact .refl _
  | raiseTest => exact Segment.object _
  | arguments => exact test_segment _ _

theorem call_segment (s : World) (args : List Async.Value) (body : Body) :
    Segment s (call s args body).2 :=
  (Segment.log s (.argumentCount args.length) rfl (fun _ => rfl)).trans (callback_segment _ _ _)

variable {s u : World} {family : Family} {args : List Async.Value} {body : Body} {x : Invocation}

theorem Performed.segment (done : Performed s family args body x u) : Segment s u := by
  obtain ⟨t,ran,_,_,_,_,attempt⟩ := done
  have effects := call_segment s.allocate args body
  rw [ran] at effects
  exact ((Segment.allocate s).trans effects).trans (Segment.attempt attempt)

theorem Performed.once (done : Performed s family args body x u) (other : Outcome) :
    u.attempt x.cap other = some u := by
  obtain ⟨_,_,_,_,_,_,attempt⟩ := done
  exact PromiseMethod.resolve_once attempt other

theorem throw_input (s : World) (args : List Async.Value) (v : Async.Value) :
    call s args (.exit true v) = (.rejected v,s.log (.argumentCount args.length)) := rfl

theorem args_success (s : World) (args expected : List Async.Value) :
    (call s args (.arguments expected)).1 = Async.unitResult ↔ args = expected := by
  rw [call,callback,← checkArgs_iff args expected]
  cases checkArgs args expected with
  | true => constructor <;> intro <;> rfl
  | false => constructor <;> intro h <;> cases h

end JsProof.Test262.AsyncPromiseTry
