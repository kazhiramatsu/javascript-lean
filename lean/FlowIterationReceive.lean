import FlowIterationData

/-!
A direct resume and a delegated receive have different gates. Check the
phase, result identity, done bit and stream state before entering a
binding. The setup expression observes the correct loop-head scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.IterationComposition
open AsyncForBinding (World Job Exit)
open Destructuring (State)
open Flow (Runs Component)

variable {m : Machine}

def takeItem (p : AsyncForBinding.Program) (h : Bool) (s : World)
    (result : AsyncGen.IteratorResult) : Option AsyncGen.Item → Code Unit
  | some (.object []) =>
    select (guard (result = ⟨.object 0,false⟩)) fun _ => item p h s
  | other => commit (AsyncForBinding.acceptItem p h s result other)

theorem take_exact (fit : data.Fits BindingComposition.machine m)
    (p : AsyncForBinding.Program) (h : Bool) (s : World)
    (result : AsyncGen.IteratorResult) (input : Option AsyncGen.Item) :
    Completes m (takeItem p h s result input) (AsyncForBinding.acceptItem p h s result input) := by
  cases input with
  | none => exact committed (AsyncForBinding.acceptItem p h s result none)
  | some x =>
    cases x with
    | object xs =>
      cases xs with
      | nil =>
        rw [takeItem,AsyncForBinding.acceptItem]
        apply selected
        exact fun _ => item_exact fit _ _ _
      | cons => exact committed none
    | _ => exact committed none

def receive (p : AsyncForBinding.Program) (h : Bool) (s : World) (direct : Option Nat)
    (input : Option AsyncGen.Item) (outcome : Async.Outcome) : Code Unit :=
  match outcome with
  | .fulfilled (.object obj) =>
    select (guard (s.core.phase = .executing)) fun _ =>
      select (s.core.result obj) fun result =>
        select (guard (result.done = input.isNone)) fun _ =>
          select (match direct with
            | some id => guard (!p.delegated ∧ obj = id ∧ s.core.stream = .direct)
            | none => guard (p.delegated ∧
                s.core.stream = if result.done then .completed else .suspendedYield)) fun _ =>
            takeItem p h {s with core := s.core.push .resume} result input
  | _ => .blocked "unsupported iterator result"

theorem receive_exact (fit : data.Fits BindingComposition.machine m)
    (p : AsyncForBinding.Program) (h : Bool) (s : World) (direct : Option Nat)
    (input : Option AsyncGen.Item) (outcome : Async.Outcome) :
    Completes m (receive p h s direct input outcome)
      (AsyncForBinding.receive p h s direct input outcome) := by
  cases outcome with
  | rejected =>
    intro u v
    constructor <;> intro bad <;> cases bad
  | fulfilled value =>
    cases value with
    | object obj =>
      rw [receive,AsyncForBinding.receive]
      apply selected
      intro _
      apply selected
      intro result
      apply selected
      intro _
      cases direct <;> apply selected <;> intro _ <;> exact take_exact fit _ _ _ _ _
    | _ =>
      intro u v
      constructor <;> intro bad <;> cases bad

open BindingComposition in
def prepare (p : AsyncForBinding.Program) : BindingComposition.Code Nat :=
  next (sequence .setup p.loop.setup) fun _ =>
    next (atomStep (AsyncForBinding.headScope p)) fun _ =>
      next (atomStep (Destructuring.expression "" p.loop.argument)) fun v =>
        atomStep (AsyncForBinding.extract v)

open BindingComposition in
theorem prepare_exact (p : AsyncForBinding.Program) :
    Exact BindingComposition.machine (prepare p) (AsyncForBinding.supply p) := by
  rw [prepare,AsyncForBinding.supply]
  apply chain (sequence_exact setup_exact _)
  intro _
  apply chain (atomic _)
  intro _
  apply chain (atomic _)
  intro _
  exact atomic _

def Starts (p : AsyncForBinding.Program) (s : World) : Prop :=
  Flow.VM.Trace BindingComposition.expansion
    (Flow.VM.start (prepare p) (Destructuring.entryState p.loop))
    (Flow.VM.start (.done (.ok s.start.ref)) s.start.data) ∧
  (!p.returns → Destructuring.global s.start.data "iterCount" = some (.num 0)) ∧
  AsyncGen.launch (AsyncForBinding.protocol p) = some s.core ∧ s.stage = .waiting

theorem starts_iff {p : AsyncForBinding.Program} {s : World} :
    Starts p s ↔ AsyncForBinding.launch p = some s := by
  rw [Starts,Flow.Effect.Implements.trace (prepare_exact p)]
  constructor
  · rintro ⟨input,count,core,stage⟩
    have ready : AsyncForBinding.initial p = some s.start := by
      rw [AsyncForBinding.initial,input]
      cases ret : p.returns with
      | true => rfl
      | false =>
        have ok := count (by rw [ret]; rfl)
        change ((guard (Destructuring.global s.start.data "iterCount" = some (.num 0)) :
          Option Unit) >>= fun _ => some s.start) = _
        rw [guard,ite_eq_left ok]
        rfl
    rw [AsyncForBinding.launch,ready]
    change (AsyncGen.launch _ >>= _) = _
    rw [core]
    cases s
    cases stage
    rfl
  · intro init
    obtain ⟨ready,core,stage⟩ := AsyncForBinding.launch_at init
    have input := AsyncForBinding.source_input ready
    refine ⟨input,?_,core,stage⟩
    intro ret
    rw [AsyncForBinding.initial,input] at ready
    by_cases ok : Destructuring.global s.start.data "iterCount" = some (.num 0)
    · exact ok
    · have off : p.returns = false := by
        cases eq : p.returns with
        | false => rfl
        | true => rw [eq] at ret; contradiction
      rw [off] at ready
      change ((guard (Destructuring.global s.start.data "iterCount" = some (.num 0)) :
        Option Unit) >>= fun _ => some s.start) = _ at ready
      rw [guard,ite_eq_right ok] at ready
      cases ready

end JsProof.Test262.IterationComposition
