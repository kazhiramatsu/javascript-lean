import Test262ModuleSyntax
import Test262AsyncPromise

/-!
Top-level Await using the same native promise records and FIFO as the
async Script fragment. Track the constructor of the thrown object next
to its allocation identity. Only the outcome of a fulfilled operand is
observable in this grammar. No code can inspect the fulfillment value.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules.Await
open JsProof.Test262.Runtime

inductive Job where
  | callback (output : Nat) (reason : Error)
  | assimilate (output source : Nat)
  | forward (output : Nat)
  | resume
  deriving Repr, DecidableEq

abbrev Queue := Async.State Job

def success : Async.Outcome := .fulfilled (.scalar .undef)
def failure (id : Nat) : Async.Outcome := .rejected (.object id)

structure Wait where
  promises : Queue := {}
  errors : List (Nat × Error) := []
  trace : List Job := []
  deriving Repr

structure Result where
  jobLog : List Job
  error : Option Error
  deriving Repr, DecidableEq

inductive Next where
  | more (s : Wait)
  | done (r : Result)
  deriving Repr

def immediate (reason : Option Error) : Option Wait := do
  let first : Queue := {}
  let outcome := if reason.isSome then failure first.fresh else success
  let p ← first.alloc.settle first.fresh outcome
  let next ← p.subscribe first.fresh .resume
  return { promises := next, errors := reason.toList.map (fun e => (first.fresh,e)) }

-- Promise.resolve().then(() => Promise.reject(error))
-- The result promise starts pending. The awaiting continuation is
-- registered before the first reaction job leaves the queue.
def chained (e : Error) : Option Wait := do
  let start : Queue := {}
  let input ← start.alloc.settle start.fresh success
  let pending ← input.alloc.subscribe start.fresh (.callback input.fresh e)
  let next ← pending.subscribe input.fresh .resume
  return { promises := next }

def advance (s : Wait) : Option Next := do
  let (job, outcome) :: rest := s.promises.queue | none
  let p := { s.promises with queue := rest }
  let trace := s.trace ++ [job]
  let next := { s with promises := p, trace }
  match job with
  | .callback output reason =>
    guard (outcome = success)
    let source := p.fresh
    let rejected ← p.alloc.settle source (failure source)
    -- A returned native promise is adopted by a separate job.
    let queued := { rejected with queue := rejected.queue ++ [(.assimilate output source, success)] }
    return .more { next with promises := queued, errors := (source, reason) :: s.errors }
  | .assimilate output source =>
    return .more { next with promises := ← p.subscribe source (.forward output) }
  | .forward output =>
    return .more { next with promises := ← p.settle output outcome }
  | .resume =>
    guard (rest.isEmpty && p.unhandled.isEmpty)
    match outcome with
    | .fulfilled _ => return .done ⟨trace, none⟩
    | .rejected (.object id) =>
      let (_, error) ← s.errors.find? (fun x => x.1 == id)
      return .done ⟨trace, some error⟩
    | _ => none

def pump : Nat → Wait → Option Result
  | 0, _ => none
  | fuel+1, s =>
    match advance s with
    | none => none
    | some (.done r) => some r
    | some (.more next) => pump fuel next

inductive Resumes : Wait → Result → Prop where
  | done : advance s = some (.done r) → Resumes s r
  | next : advance s = some (.more t) → Resumes t r → Resumes s r

theorem pump_sound {fuel s r} (h : pump fuel s = some r) : Resumes s r := by
  induction fuel generalizing s with
  | zero => cases h
  | succ n ih =>
    rw [pump] at h
    cases step : advance s with
    | none => rw [step] at h; cases h
    | some out =>
      rw [step] at h
      cases out with
      | done v => cases h; exact .done step
      | more t => exact .next step (ih h)

theorem Resumes.unique {s a b} (ha : Resumes s a) (hb : Resumes s b) : a = b := by
  induction ha with
  | done one =>
    cases hb with
    | done two => cases Option.some.inj (one.symm.trans two); rfl
    | next two _ => cases Option.some.inj (one.symm.trans two)
  | next one _ ih =>
    cases hb with
    | done two => cases Option.some.inj (one.symm.trans two)
    | next two later =>
      cases Option.some.inj (one.symm.trans two)
      exact ih later

def wait (start : Option Wait) : Option Result := start.bind (pump 8)

theorem wait_sound {start r} (h : wait start = some r) :
    ∃ s, start = some s ∧ Resumes s r := by
  cases start with
  | none => cases h
  | some s => exact ⟨s, rfl, pump_sound (fuel := 8) h⟩

theorem fulfilled : wait (immediate none) = some ⟨[.resume], none⟩ := rfl

theorem rejected (e : Error) : wait (immediate (some e)) = some ⟨[.resume], some e⟩ := rfl

theorem reaction_order (e : Error) :
    wait (chained e) = some ⟨[.callback 1 e, .assimilate 1 2, .forward 1, .resume], some e⟩ := rfl

theorem insufficient (e : Error) : (chained e).bind (pump 3) = none := rfl

end JsProof.Test262.Modules.Await
