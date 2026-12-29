import Test262ModuleSourceAwait

/-!
The observable promise chain used by two sequential throwsAsync calls
on native imports. An ignored then result is still allocated and settled.
The adoption job for the helper is separate from the reaction that
forwards the import's rejection. Either can be queued first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceThrows
open Async (Outcome Job)
open ModuleSourceAwait (completed)
open DynamicSource (Phase)

inductive Action where
  | forward (toId ignored : Nat)
  | inspect (index target : Nat)
  | adopt (source target : Nat)
  | transfer (target ignored : Nat)
  | resume (index : Nat)
  | done (ignored : Nat)
  deriving Repr, DecidableEq

abbrev Engine := Async.State Action

structure Journal where
  engine : Engine
  entered : List Phase := []
  checked : List Nat := []
  resumed : List Nat := []
  reports : Nat := 0
  deriving Repr

structure Timing where
  first : Bool
  second : Bool

-- Error objects at the two rejection sites have distinct identities.
def rejectAt (i : Nat) : Outcome := .rejected (.object i)

def startOne (s : Journal) (index : Nat) (phase : Phase) (early : Bool) : Option Journal := do
  let target := s.engine.fresh
  let source := target + 1
  let intermediate := target + 2
  let ignored := target + 3
  let checked := target + 4
  let e := s.engine.alloc.alloc
  let e ← if early then e.settle source (rejectAt index) else pure e
  let e ← e.alloc.alloc.subscribe source (.forward intermediate ignored)
  let e ← e.alloc.subscribe intermediate (.inspect index checked)
  let e := {e with queue := e.queue ++ [(Action.adopt checked target,completed)]}
  let e ← e.subscribe target (.resume index)
  let e ← if early then pure e else e.settle source (rejectAt index)
  return {s with engine:=e,entered:=s.entered ++ [phase]}

def start (t : Timing) : Option Journal := do
  let e : Engine := {}
  let s ← startOne {engine:=e.alloc} 0 .source t.first
  let e ← s.engine.alloc.subscribe 0 (.done s.engine.fresh)
  return {s with engine:=e}

def forwardResult (e : Engine) (result : Outcome) (target ignored : Nat) : Option Engine := do
  let e ← e.settle target result
  e.settle ignored completed

def react (t : Timing) (s : Journal) (job : Job Action) : Option Journal := do
  let (a,result) := job
  match a with
  | .forward target ignored | .transfer target ignored =>
    return {s with engine:=← forwardResult s.engine result target ignored}
  | .adopt source target =>
    let e ← s.engine.alloc.subscribe source (.transfer target s.engine.fresh)
    return {s with engine:=e}
  | .inspect index target =>
    guard (result == rejectAt index)
    let e ← s.engine.settle target completed
    return {s with engine:=e,checked:=s.checked ++ [index]}
  | .resume index =>
    guard (result == completed)
    let u := {s with resumed:=s.resumed ++ [index]}
    if index == 0 then startOne u 1 .evaluation t.second
    else
      guard (index == 1)
      return {u with engine:=← u.engine.settle 0 completed}
  | .done ignored =>
    guard (result == completed)
    return {s with engine:=← s.engine.settle ignored completed,reports:=s.reports + 1}

def pop (s : Journal) (tail : List (Job Action)) := {s with engine:={s.engine with queue:=tail}}

def run (t : Timing) : Nat → Journal → Option Journal
  | 0,_ => none
  | n+1,s =>
    match s.engine.queue with
    | [] => some s
    | j :: js => (react t (pop s js) j).bind (run t n)

inductive Runs (t : Timing) : Journal → Journal → Prop where
  | stop : s.engine.queue = [] → Runs t s s
  | step : s.engine.queue = j :: js → react t (pop s js) j = some next →
    Runs t next last → Runs t s last

theorem runs {t n s last} (h : run t n s = some last) : Runs t s last := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [run] at h
    cases eq : s.engine.queue with
    | nil =>
      rw [eq] at h
      cases h
      exact .stop eq
    | cons j js =>
      rw [eq] at h
      obtain ⟨next,reaction,tail⟩ := Objects.Assign.bind_some_iff.mp h
      exact .step eq reaction (ih tail)

theorem Runs.unique {t s a b} (first : Runs t s a) (second : Runs t s b) : a = b := by
  induction first generalizing b with
  | stop empty =>
    cases second with
    | stop => rfl
    | step eq => rw [empty] at eq; cases eq
  | step eq one _ ih =>
    cases second with
    | stop empty => rw [empty] at eq; cases eq
    | step eq' two rest =>
      rw [eq] at eq'
      cases eq'
      cases Option.some.inj (one.symm.trans two)
      exact ih rest

structure Finished (s : Journal) : Prop where
  entered : s.entered = [.source,.evaluation]
  checked : s.checked = [0,1]
  resumed : s.resumed = [0,1]
  reports : s.reports = 1
  complete : s.engine.lookup 0 = some (.settled completed)
  calls : s.engine.lookup 2 = some (.settled (rejectAt 0)) ∧
    s.engine.lookup 9 = some (.settled (rejectAt 1))
  clean : s.engine.queue = [] ∧ s.engine.unhandled = []

def Success (t : Timing) : Prop :=
  ∃ first last, start t = some first ∧ Runs t first last ∧ Finished last

theorem all_timings (t : Timing) : Success t := by
  let first := (start t).getD {engine:={}}
  let last := (run t 12 first).getD {engine:={}}
  refine ⟨first,last,?_,runs (n:=12) ?_,?_⟩
  · obtain ⟨a,b⟩ := t
    cases a <;> cases b <;> rfl
  · obtain ⟨a,b⟩ := t
    cases a <;> cases b <;> rfl
  · obtain ⟨a,b⟩ := t
    cases a <;> cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩

end JsProof.Test262.ModuleSourceThrows
