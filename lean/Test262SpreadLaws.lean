import Test262SpreadExec

/-! Every iteration in a checked script exposes the ordered yielded
prefix and its final IteratorStepValue, or the exact acquisition error.
The tail of an argument list is unreachable after an exception. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpreadScripts
open Spread

inductive Iterated (seq : Sequence) : Run → Prop where
  | failed : acquire seq.ops seq.start = .failed phase e final →
      Iterated seq ⟨.abrupt phase e,final,[]⟩
  | ready : acquire seq.ops seq.start = .ready r first →
      Prefix seq.ops r first items last → stepValue seq.ops r last = .stop status final →
      items.length < seq.fuel → Iterated seq ⟨status,final,items⟩

theorem iteration_iff (seq : Sequence) (out : Run) : seq.run = some out ↔ Iterated seq out := by
  constructor
  · intro ok
    unfold Sequence.run expand at ok
    cases acquisition : acquire seq.ops seq.start with
    | failed =>
      rw [acquisition] at ok
      cases ok
      exact .failed acquisition
    | ready =>
      rw [acquisition] at ok
      obtain ⟨status,final,items⟩ := out
      obtain ⟨steps,small⟩ := collect_iff.mp ok
      obtain ⟨_,prior,hit⟩ := visits_iff.mp steps
      exact .ready acquisition prior hit small
  · intro ok
    unfold Sequence.run expand
    cases ok with
    | failed hit => rw [hit]
    | ready hit prior stop small =>
      rw [hit]
      exact collect_iff.mpr ⟨visits_iff.mpr ⟨_,prior,stop⟩,small⟩

theorem Iterated.deterministic {seq : Sequence} {a b : Run}
    (x : Iterated seq a) (y : Iterated seq b) : a = b :=
  Option.some.inj (((iteration_iff _ _).mpr x).symm.trans ((iteration_iff _ _).mpr y))

def Performs (s : State) (a : Action) (t : State) : Prop :=
  match a with
  | .atom n => t = s.add n
  | .missing => t = s.unbound
  | .iterate seq assign => ∃ out, Iterated seq out ∧ t = s.accept assign out

theorem eval_iff (s : State) (a : Action) (t : State) :
    a.eval s = some t ↔ Performs s a t := by
  cases a with
  | atom | missing => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
  | iterate seq assign =>
    change seq.run.map (s.accept assign) = some t ↔ ∃ _, _ ∧ _
    constructor
    · intro ok
      cases ran : seq.run with
      | none => rw [ran] at ok; cases ok
      | some out =>
        rw [ran] at ok
        cases ok
        exact ⟨out,(iteration_iff _ _).mp ran,rfl⟩
    · rintro ⟨out,steps,rfl⟩
      rw [(iteration_iff _ _).mpr steps]
      rfl

inductive Evaluates (env : Setup) : State → List Slot → State → Prop where
  | nil : Evaluates env s [] s
  | stopped : s.failure = some e → Evaluates env s (slot :: tail) s
  | cons : s.failure = none → classify env slot = some a → Performs s a t →
      Evaluates env t tail final → Evaluates env s (slot :: tail) final

theorem execute_iff (env : Setup) (s : State) (xs : List Slot) (final : State) :
    execute env s xs = some final ↔ Evaluates env s xs final := by
  induction xs generalizing s with
  | nil => exact ⟨fun eq => by cases eq; exact .nil,fun ok => by cases ok; rfl⟩
  | cons slot tail ih =>
    constructor
    · intro ran
      rw [execute] at ran
      cases hit : s.failure with
      | some e => rw [hit] at ran; cases ran; exact .stopped hit
      | none =>
        rw [hit] at ran
        cases resolved : classify env slot with
        | none => rw [resolved] at ran; cases ran
        | some a =>
          rw [resolved] at ran
          change (a.eval s).bind (fun t => execute env t tail) = some final at ran
          cases value : a.eval s with
          | none => rw [value] at ran; cases ran
          | some t =>
            rw [value] at ran
            exact .cons hit resolved ((eval_iff _ _ _).mp value) ((ih t).mp ran)
    · intro ran
      cases ran with
      | stopped hit => rw [execute,hit]
      | cons hit resolved step rest =>
        rw [execute,hit,resolved]
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [(eval_iff _ _ _).mpr step]
        exact (ih _).mpr rest

theorem Evaluates.deterministic {env : Setup} {s x y : State} {xs : List Slot}
    (left : Evaluates env s xs x) (right : Evaluates env s xs y) : x = y :=
  Option.some.inj (((execute_iff _ _ _ _).mpr left).symm.trans ((execute_iff _ _ _ _).mpr right))

theorem abort_preserves {s : State} {e : Failure} (bad : s.failure = some e)
    (env : Setup) (tail : List Slot) : execute env s tail = some s := by
  cases tail with
  | nil => rfl
  | cons => rw [execute,bad]

theorem abrupt_prefix {env : Setup} {slot : Slot} {s : State} {seq : Sequence}
    {assign : Bool} {phase : Access} {e : Failure} {t : Cursor} {prior : List Nat}
    (ready : s.failure = none) (resolved : classify env slot = some (.iterate seq assign))
    (steps : Iterated seq ⟨.abrupt phase e,t,prior⟩) (tail : List Slot) :
    execute env s (slot :: tail) =
      some ⟨s.items ++ prior,s.alias || assign,⟨.abrupt phase e,t,prior⟩ :: s.runs,some e⟩ := by
  apply (execute_iff _ _ _ _).mpr
  exact .cons ready resolved ⟨_,steps,rfl⟩
    ((execute_iff _ _ _ _).mp (abort_preserves (e := e) rfl env tail))

end JsProof.Test262.SpreadScripts
