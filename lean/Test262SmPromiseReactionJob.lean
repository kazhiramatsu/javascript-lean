import Test262SmPromiseReactionCapability

/-!
One handler job for each already fulfilled source. Contrast a no-op custom resolver with a pending native promise, and prove both the raw output and the absence of another job. Throws exercise rejection and rejection tracking.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseReaction
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto)
open PromiseSurface (ctor proto speciesKey access prototypeObject)

inductive Handler where
  | empty
  | raises (n : Nat)
  deriving Repr, Lean.ToExpr

def handlerResult (code : Handler) : Async.Outcome :=
  match code with
  | .empty => OutcomeOf .undef
  | .raises n => .rejected (PromiseMethod.number n)

def completion (code : Handler) : Async.Outcome → Async.Outcome
  | .fulfilled _ => handlerResult code
  | .rejected v => .rejected v

def channel (pair : Pair) : Async.Outcome → ObjectId
  | .fulfilled _ => pair.resolve
  | .rejected _ => pair.reject

structure Receipt where
  input : Async.Outcome
  handler : Bool
  callback : ObjectId
  settlement : Async.Outcome
  after : State

-- The absence of a rejection handler in both programs forwards a
-- rejection without calling the user function. Custom resolve and
-- reject are empty closures and never modify the native table.
def discharge (s : State) (target : Option Nat) (out : Async.Outcome) : Option State :=
  match target with
  | none => some s
  | some i => s.settle i out

def step (s : State) (code : Handler) : Option Receipt := do
  let (k,arg) :: rest := s.queue | none
  let out := completion code arg
  let next ← discharge {s with queue := rest} k.destination out
  return ⟨arg,!arg.isRejection,channel k.cap out,out,next⟩

theorem external_head (s : State) (code : Handler) (k : Pair) (x : Async.Outcome)
    (tail : List (Async.Job Reaction)) :
    step {s with queue := (⟨k,none⟩,x) :: tail} code =
    some ⟨x,!x.isRejection,channel k (completion code x),completion code x,
      {s with queue := tail}⟩ := rfl

theorem native_head (s : State) (code : Handler) (k : Pair) (i : Nat)
    (x : Async.Outcome) (tail : List (Async.Job Reaction)) {ks}
    (pending : s.lookup i = some (.pending ks)) :
    step {s with queue := (⟨k,some i⟩,x) :: tail} code =
      some ⟨x,!x.isRejection,channel k (completion code x),completion code x,
        ({s with queue := tail} : State).notify i ks (completion code x)⟩ := by
  have valid : (completion code x).supported = true := by cases x <;> cases code <;> rfl
  have done := Async.State.settle_pending (s := {s with queue := tail}) pending _ valid
  change (({s with queue := tail} : State).settle i (completion code x) >>= fun t =>
    some (⟨x,!x.isRejection,channel k (completion code x),completion code x,t⟩ : Receipt)) = _
  rw [done]
  rfl

def endState (r : Route) (x : Datum) (code : Handler) : State :=
  match r with
  | .custom => sourceState x
  | .borrowed => (sourceState x).alloc.notify 1 [] (handlerResult code)

def receipt (r : Route) (x : Datum) (code : Handler) : Receipt :=
  ⟨OutcomeOf x,true,channel r.handlers.1 (handlerResult code),handlerResult code,endState r x code⟩

theorem delivered (r : Route) (x : Datum) (code : Handler) :
    step (queued r x) code = some (receipt r x code) ∧
    (endState r x code).queue = [] ∧
    (endState r x code).lookup 0 = some (.settled (OutcomeOf x)) ∧
    step (endState r x code) code = none := by
  cases r <;> cases code <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem custom_ignored (x : Datum) (code : Handler) :
    (reserve .custom (sourceState x)).1.destination = none ∧
    endState .custom x code = sourceState x ∧
    (endState .custom x code).lookup 1 = none := ⟨rfl,rfl,rfl⟩

theorem borrowed_local (x : Datum) (code : Handler) :
    (queued .borrowed x).lookup 1 = some (.pending []) ∧
    (endState .borrowed x code).lookup 1 = some (.settled (handlerResult code)) ∧
    (endState .borrowed x code).unhandled =
      if (handlerResult code).isRejection then [1] else [] := by
  cases code <;> exact ⟨rfl,rfl,rfl⟩

def Success (r : Route) (x : Datum) (code : Handler) : Prop :=
  Selection r ∧ Captured r.provider r.result.2 r.handlers.1 r.handlers.2 ∧
  attach (prepare r x).2 0 (prepare r x).1 = some (queued r x) ∧
  ∃ done, step (queued r x) code = some done ∧ done.input = OutcomeOf x ∧
    done.handler = true ∧ done.callback = r.handlers.1.resolve ∧
    done.settlement = OutcomeOf .undef ∧ done.after.unhandled = [] ∧
    done.after.queue = [] ∧ done.after.lookup 0 = some (.settled (OutcomeOf x))

theorem success_iff (r : Route) (x : Datum) (code : Handler) :
    Success r x code ↔ code = .empty := by
  have facts := delivered r x code
  constructor
  · rintro ⟨_,_,_,done,run,_,_,_,out,_⟩
    rw [facts.1] at run
    cases Option.some.inj run
    cases code with
    | empty => rfl
    | raises => cases out
  · rintro rfl
    have reg := deferred r x
    refine ⟨selection _,reg.1,reg.2.2.2.1,_,facts.1,rfl,rfl,rfl,rfl,?_,facts.2.1,facts.2.2.1⟩
    cases r <;> rfl

end JsProof.Test262.SmPromiseReaction
