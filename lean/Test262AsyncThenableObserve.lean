import Test262AsyncThenableResult

/-!
Handlers run only on the observed polarity. An omitted rejection
listener propagates its input to the derived promise. An inline guard
can report its own failure and return normally. A thrown assertion
rejects the derived promise instead. Success requires the actual
polarity and the values of all executed observer clauses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open Async (Outcome bind_some)
open PromiseMethod (Pair)

inductive Decision where
  | verified
  | complaint (message : Values.Text)
  | assertion
  | propagate
  deriving Repr, DecidableEq

def Check.failed : Check → Decision
  | .strict _ msg => .complaint msg
  | _ => .assertion

theorem Check.failed_ne (x : Check) : x.failed ≠ .verified := by
  cases x <;> intro eq <;> cases eq

def verify (op : AsyncPromiseIter.Op) (sample : Sample) : List Check → Option Decision
  | [] => some .verified
  | x::xs => do
    if ← x.evaluate op sample then verify op sample xs else return x.failed

theorem verify_iff (op : AsyncPromiseIter.Op) (sample : Sample) (xs : List Check) :
    verify op sample xs = some .verified ↔ ∀ x ∈ xs, x.evaluate op sample = some true := by
  induction xs with
  | nil => exact ⟨fun _ _ x => (nomatch x),fun _ => rfl⟩
  | cons x xs ih =>
    rw [verify]
    constructor
    · intro ok
      obtain ⟨b,checked,ok⟩ := bind_some ok
      cases b with
      | false => exact False.elim (x.failed_ne (Option.some.inj ok))
      | true =>
        intro y hit
        cases hit with
        | head => exact checked
        | tail _ h => exact ih.mp ok _ h
    · intro all
      rw [all x (.head _)]
      exact ih.mpr (fun y h => all y (.tail _ h))

def File.decide (f : File) (sample : Sample) : Option Decision :=
  if sample.value.isRejection == f.client.rejection then verify f.operation sample f.client.checks
  else match f.client.fallback with
    | none => some .propagate
    | some msg => some (.complaint msg)

theorem File.decide_iff (f : File) (sample : Sample) :
    f.decide sample = some .verified ↔
      sample.value.isRejection = f.client.rejection ∧
      ∀ x ∈ f.client.checks, x.evaluate f.operation sample = some true := by
  unfold decide
  by_cases same : sample.value.isRejection = f.client.rejection
  · rw [ite_eq_left (beq_iff_eq.mpr same),verify_iff]
    exact ⟨fun ok => ⟨same,ok⟩,fun ok => ok.2⟩
  · rw [ite_eq_right (fun eq => same (beq_iff_eq.mp eq))]
    constructor
    · cases f.client.fallback <;> intro eq <;> cases eq
    · exact fun ok => False.elim (same ok.1)

def State.sampleNow (s : State) (r : Outcome) : Sample :=
  ⟨r,s.rows,s.count,s.world.sequence⟩

def State.snapshot (s : State) (sample : Sample) : State :=
  ({s with sample := some sample} : State).log (.inspect sample)

def State.report (s : State) (v : Async.Value) : State :=
  (s.replace (s.world.report v)).log .report

def State.check (s : State) (ok : Bool) : State := s.replace (s.world.check ok)

def publish (s : State) (chained : Bool) (child : Pair) (r : Outcome) :
    Decision → Option State
  | .verified =>
    let t := s.check true
    (if chained then t else t.report Async.undef).attempt child Async.unitResult
  | .assertion => (s.check false).attempt child (.rejected failure)
  | .complaint message => (s.report (.scalar (.text message))).attempt child Async.unitResult
  | .propagate => s.attempt child r

def inspect (f : File) (s : State) (child : Pair) (r : Outcome) : Option State := do
  guard s.sample.isNone
  let sample := s.sampleNow r
  let chosen ← f.decide sample
  publish (s.snapshot sample) f.client.chained child r chosen

def report (s : State) (child : Pair) (r : Outcome) : Option State :=
  (s.report (PromiseMethod.value r)).attempt child Async.unitResult

end JsProof.Test262.AsyncThenable
