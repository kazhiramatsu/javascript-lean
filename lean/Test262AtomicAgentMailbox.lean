import Test262AtomicNotify
import Test262AtomicImmediate

/-!
One agent, one parent and a FIFO host channel. The parent waits for the shared RUNNING cell, then consumes the literal number of reports. The harness waits again on an empty queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

/-- One producer owns the future messages. A FIFO mailbox connects its
publication events to the consuming getReport loop. -/
structure Mail where
  active : Bool := false
  observed : Bool := false
  left : Bool := false
  future : List Text := []
  buffered : List Text := []
  received : List Text := []

inductive Event where
  | load (started : Bool)
  | announce
  | send (data : Text)
  | poll
  | read (data : Text)
  | leave
  deriving Repr, DecidableEq

/-- Any number of unsuccessful polls may be interleaved. Neither
tryYield nor the duration of an individual sleep orders the reports. -/
inductive Step : Mail → Event → Mail → Prop where
  | spin : s.observed = false → s.active = false → Step s (.load false) s
  | announce : s.active = false → Step s .announce {s with active := true}
  | see : s.observed = false → s.active = true → Step s (.load true) {s with observed := true}
  | send : s.active = true → s.left = false → s.future = x::xs →
      Step s (.send x) {s with future := xs, buffered := s.buffered ++ [x]}
  | miss : s.observed = true → s.buffered = [] → s.future ≠ [] → Step s .poll s
  | take : s.observed = true → s.buffered = x::xs →
      Step s (.read x) {s with buffered := xs, received := s.received ++ [x]}
  | leave : s.active = true → s.left = false → s.future = [] →
      Step s .leave {s with left := true}

inductive Steps : Mail → List Event → Mail → Prop where
  | done : Steps s [] s
  | cons : Step s e t → Steps t rest u → Steps s (e::rest) u

def initial (messages : List Text) : Mail := {future := messages}

structure Accounted (messages : List Text) (s : Mail) : Prop where
  split : s.received ++ (s.buffered ++ s.future) = messages
  prior : s.observed = true → s.active = true
  closed : s.left = true → s.active = true ∧ s.future = []

theorem initial_ok (messages : List Text) : Accounted messages (initial messages) :=
  ⟨rfl,fun bad => (by cases bad),fun bad => (by cases bad)⟩

theorem Step.preserves (e : Step s event t) (ok : Accounted messages s) :
    Accounted messages t := by
  cases e with
  | spin | miss => exact ok
  | announce => exact ⟨ok.split,fun _ => rfl,fun left => ⟨rfl,(ok.closed left).2⟩⟩
  | see _ active => exact ⟨ok.split,fun _ => active,ok.closed⟩
  | leave active _ empty => exact ⟨ok.split,ok.prior,fun _ => ⟨active,empty⟩⟩
  | send _ live future =>
    refine ⟨?_,ok.prior,fun left => ?_⟩
    · dsimp only
      rw [List.append_assoc,← ok.split,future]
      rfl
    · have bad := live.symm.trans left
      cases bad
  | take _ buffered =>
    refine ⟨?_,ok.prior,ok.closed⟩
    dsimp only
    rw [List.append_assoc,← ok.split,buffered]
    rfl

theorem Steps.preserves (e : Steps s events t) (ok : Accounted messages s) :
    Accounted messages t := by
  induction e with
  | done => exact ok
  | cons head _ ih => exact ih (head.preserves ok)

structure Finished (s : Mail) : Prop where
  seen : s.observed = true
  exited : s.left = true
  drained : s.buffered = []

theorem received_all (run : Steps (initial messages) trace last) (done : Finished last) :
    last.received = messages := by
  have endState := run.preserves (initial_ok _)
  have split := endState.split
  rw [done.drained,(endState.closed done.exited).2,List.nil_append,List.append_nil] at split
  exact split

theorem Steps.append (a : Steps s left t) (b : Steps t right u) :
    Steps s (left ++ right) u := by
  induction a with
  | done => exact b
  | cons head _ ih => exact .cons head (ih b)

theorem drain (s : Mail) (seen : s.observed = true) (left : s.left = true) :
    ∃ trace last, Steps s trace last ∧ Finished last := by
  generalize current : s.buffered = pending
  induction pending generalizing s with
  | nil => exact ⟨[],s,.done,seen,left,current⟩
  | cons x xs ih =>
    let t := {s with buffered := xs, received := s.received ++ [x]}
    obtain ⟨es,u,tail,done⟩ := ih t seen left rfl
    exact ⟨_,u,.cons (.take seen current) tail,done⟩

theorem remaining (s : Mail) (seen : s.observed = true)
    (ok : Accounted messages s) : ∃ trace last, Steps s trace last ∧ Finished last := by
  generalize current : s.future = pending
  induction pending generalizing s with
  | nil =>
    cases l : s.left with
    | true => exact drain s seen l
    | false =>
      obtain ⟨es,u,tail,done⟩ := drain {s with left := true} seen rfl
      exact ⟨_,u,.cons (.leave (ok.prior seen) l current) tail,done⟩
  | cons x xs ih =>
    have live : s.left = false := by
      cases l : s.left with
      | false => rfl
      | true => cases ((ok.closed l).2.symm.trans current)
    let t := {s with future := xs, buffered := s.buffered ++ [x]}
    have head : Step s (.send x) t := .send (ok.prior seen) live current
    obtain ⟨es,u,tail,done⟩ := ih t seen (head.preserves ok) rfl
    exact ⟨_,u,.cons head tail,done⟩

theorem started (s : Mail) (active : s.active = true) (ok : Accounted messages s) :
    ∃ trace last, Steps s trace last ∧ Finished last := by
  cases seen : s.observed with
  | true => exact remaining s seen ok
  | false =>
    have e : Step s (.load true) {s with observed := true} := .see seen active
    obtain ⟨es,u,tail,done⟩ := remaining _ rfl (e.preserves ok)
    exact ⟨_,u,.cons e tail,done⟩

/-- Every finite prefix has a successful finite continuation. Infinite
starvation is excluded by the host fairness assumption. -/
theorem progress (run : Steps (initial messages) trace s) :
    ∃ more last, Steps s more last ∧ Finished last ∧ last.received = messages := by
  have ok := run.preserves (initial_ok _)
  have extension : ∃ more last, Steps s more last ∧ Finished last := by
    cases active : s.active with
    | true => exact started s active ok
    | false =>
      have e : Step s .announce {s with active := true} := .announce active
      obtain ⟨es,u,tail,done⟩ := started _ rfl (e.preserves ok)
      exact ⟨_,u,.cons e tail,done⟩
  obtain ⟨es,t,tail,done⟩ := extension
  exact ⟨es,t,tail,done,received_all (run.append tail) done⟩

end JsProof.Test262.AtomicAgent
