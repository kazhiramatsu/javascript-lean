import Test262BufferAttemptDecode

/-!
Validation compares the exact exception class and the complete ordered callback log.
No ready status is accepted by an exception assertion. Both caller modes preserve
all exceptional effects, including reentrant and earlier detachment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferAttempt
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Attempt


def caseRun (op : Operation) (c : Case) : Option Report :=
  match attempt op c.slots c.argument with
  | none => none
  | some r => if r.phase.status = c.expected ∧ r.trace = c.log then some r else none

structure Matched (op : Operation) (c : Case) (r : Report) : Prop where
  ran : Attempted op c.argument c.slots r
  exception : r.phase.status = c.expected
  effects : r.trace = c.log

theorem caseRun_iff {op c r} : caseRun op c = some r ↔ Matched op c r := by
  constructor
  · intro h
    rw [caseRun] at h
    split at h
    · cases h
    next out ran =>
      split at h
      next ok =>
        cases h
        exact ⟨attempted_iff.mp ran,ok.1,ok.2⟩
      · cases h
  · rintro ⟨ran,e,trace⟩
    simp only [caseRun,attempted_iff.mpr ran,e,trace,and_self,ite_true]

def report (op : Operation) : List Case → Option (List Report)
  | [] => some []
  | c :: cs => do
    let r ← caseRun op c
    let t ← report op cs
    return r :: t

inductive Reported (op : Operation) : List Case → List Report → Prop
  | nil : Reported op [] []
  | cons : Matched op c r → Reported op cs rs → Reported op (c::cs) (r::rs)

theorem Reported.done (ok : Reported op cs rs) : report op cs = some rs := by
  induction ok with
  | nil => rfl
  | cons step _ ih => rw [report,caseRun_iff.mpr step,ih]; rfl

theorem report_iff {op cs rs} : report op cs = some rs ↔ Reported op cs rs := by
  refine ⟨?_,Reported.done⟩
  induction cs generalizing rs with
  | nil => intro h; cases h; exact .nil
  | cons c cs ih =>
    rw [report]
    cases step : caseRun op c with
    | none => intro h; cases h
    | some r =>
      cases rest : report op cs with
      | none => intro h; cases h
      | some t => intro h; cases h; exact .cons (caseRun_iff.mp step) (ih rest)

theorem Reported.count (ok : Reported op cs rs) : rs.length = cs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def requirement (p : Program) :=
  match p.test with
  | .extensible => extensible p.op
  | _ => available p.op

def run (_strict : Bool) (p : Program) : Option (List Report) :=
  if requirement p then report p.op p.calls else none

structure Runs (_strict : Bool) (p : Program) (rs : List Report) : Prop where
  method : Get inert (methodHeap p.op) 0 (methodKey p.op) (.object 0) 1
    (.normal (.object 1),methodHeap p.op)
  extent : p.test = .extensible → Reflection.Performed 0 inert (methodHeap p.op) 1 .extensible
      (.normal (flagValue true),methodHeap p.op)
  calls : Reported p.op p.calls rs

theorem run_iff {strict p rs} : run strict p = some rs ↔ Runs strict p rs := by
  have info := intrinsic p.op
  have ok : requirement p = true := by
    rw [requirement]
    cases p.test <;> first | exact info.2.2.1 | exact info.2.2.2
  simp only [run,ok,ite_true,report_iff]
  exact ⟨fun steps => ⟨info.1,fun _ => info.2.1,steps⟩,fun steps => steps.calls⟩

theorem Runs.same {s t p x y} (first : Runs s p x) (second : Runs t p y) : x = y :=
  Option.some.inj (first.calls.done.symm.trans second.calls.done)

def reentered : List Report :=
  [⟨.detached,some (.detached (some 1024)),[.valueOf,.detach,.called]⟩,
   ⟨.detached,some (.detached (some 1024)),[.valueOf,.called]⟩]

theorem reentry (s : Bool) : Runs s ⟨.resize,.reenter⟩ reentered :=
  run_iff.mp rfl

theorem reentry_only {s rs} (ok : Runs s ⟨.resize,.reenter⟩ rs) : rs = reentered :=
  ok.same (reentry s)

theorem hostile_order {op s rs} (ok : Runs s ⟨op,.hostile⟩ rs) :
    rs = [⟨.conversion,some (block op.shared 0 (if op.needsLimit then some 4 else none)),
      [.valueOf,.toString]⟩] := by
  apply ok.same (t := s)
  cases op with
  | move m => cases m <;> exact run_iff.mp rfl
  | _ => exact run_iff.mp rfl

end JsProof.Test262.BufferAttempt
