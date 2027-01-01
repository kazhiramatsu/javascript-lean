import FlowAsyncPromiseIterNative

/-! The getter, call, next lookup, step and field accesses are ordered
    separately. A throwing done getter suppresses the value getter,
    including a value getter which would itself fail the host. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

open AsyncPromiseIter (Custom increment Prepared Acquired)
variable {m : System} {s : World} {subj : Subject}

theorem emittedAlone {v : Items} {c : Code Items} {out : Option Ledger} {log : Log}
    (ok : Stage m c (s.emit log) v out []) : Stage m (emit log c) s v out log := by
  intro a t
  have h : Runs m (emit log c) s a t ↔ v = a ∧ ∃ p, out = some p ∧
      t = (s.store p).emit (log ++ []) := Stage.emitted _ ok
  rw [List.append_nil] at h
  exact h

theorem combined (s : World) (a b : Log) : (s.emit a).emit b = s.emit (a ++ b) := by
  simp only [World.emit,List.append_assoc]

def custom (it : Custom) : Code Items :=
  emit [.advance] <| emit (increment it.advance) <|
    match it.next with
    | .throws => reject .saved
    | .badDone _ => emit [.doneGet] (reject .saved)
    | .badValue count =>
      emit [.doneGet,.valueGet] <| emit (increment count) (reject .saved)

theorem custom_exact (ready : s.ledger = AsyncPromiseIter.reserved)
    (op : AsyncPromiseIter.Op) (it : Custom) :
    Stage m (custom it) s (.error .saved)
      (AsyncPromiseIter.prepareAggregate op (.error .saved)) it.step.effects := by
  obtain ⟨entry,adv,next,close⟩ := it
  cases next with
  | throws =>
    apply Stage.emitted [.advance]
    apply Stage.emitted (increment adv)
    apply reject_exact
    exact ready
  | badDone =>
    apply Stage.emitted [.advance]
    apply Stage.emitted (increment adv)
    apply Stage.emitted [.doneGet]
    apply reject_exact
    exact ready
  | badValue count =>
    apply Stage.emitted [.advance]
    apply Stage.emitted (increment adv)
    apply Stage.emitted [.doneGet,.valueGet]
    apply emittedAlone
    apply reject_exact
    exact ready

abbrev Opened := Except Failure AsyncPromiseIter.Iterator

def acquire (subject : Subject) (k : Opened → Code Items) : Code Items :=
  emit [.symbolGet] <|
    match subject.methodOf with
    | .abrupt why => k (.error why)
    | .absent => k (.error .typeError)
    | .callable count value =>
      emit [.enter] <| emit (increment count) <|
        match value with
        | .primitive _ => k (.error .typeError)
        | .object it => emit [.nextGet] (k (.ok it))

theorem acquire_exact {x : Opened} {log tail : Log} {k : Opened → Code Items}
    {out : Option Ledger} {v : Items} (got : Acquired subj x log)
    (next : Stage m (k x) (s.emit log) v out tail) :
    Stage m (acquire subj k) s v out (log ++ tail) := by
  cases got with
  | throws h | missing h =>
    rw [acquire,h]
    exact Stage.emitted _ next
  | primitive h =>
    rw [acquire,h,List.append_assoc]
    apply Stage.emitted [.symbolGet]
    apply Stage.emitted [.enter]
    apply Stage.emitted
    simp only [combined,List.cons_append,List.nil_append]
    exact next
  | opened h =>
    rw [acquire,h,List.append_assoc,List.append_assoc]
    apply Stage.emitted [.symbolGet]
    apply Stage.emitted [.enter]
    apply Stage.emitted
    apply Stage.emitted [.nextGet]
    simp only [combined,List.cons_append,List.nil_append]
    exact next

def advance (op : AsyncPromiseIter.Op) : Opened → Code Items
  | .error why => reject why
  | .ok (.native xs) => native op xs
  | .ok (.custom it) => custom it

def invoke (op : AsyncPromiseIter.Op) (subject : Subject) : Code Items :=
  allocate <| allocate <| allocate <| emit [.resolveGet] (acquire subject (advance op))

theorem invoke_exact (op : AsyncPromiseIter.Op) {a : Attempt} (got : Prepared subj a) :
    Stage m (invoke op subj) initial a.result
      (AsyncPromiseIter.prepareAggregate op a.result) a.effects := by
  iterate 3 apply Stage.allocate
  cases got with
  | @failed e log h =>
    apply Stage.emitted [.resolveGet]
    rw [← List.append_nil log]
    apply acquire_exact h
    exact reject_exact rfl _ _
  | stringOrEmpty h =>
    apply Stage.emitted [.resolveGet]
    apply acquire_exact h
    exact native_exact rfl _ _
  | stopped h failed _ =>
    rw [(AsyncPromiseIter.custom_abrupt _).1] at failed
    cases failed
    apply Stage.emitted [.resolveGet]
    apply acquire_exact h
    exact custom_exact rfl _ _

end JsProof.Test262.AsyncPromiseIterComposition
