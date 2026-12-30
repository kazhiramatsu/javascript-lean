import ObjectAssignPlan
import ObjectRegExpContextExec
import ObjectRegExpRecompile

/-! RegExpBuiltinExec, ECMA-262 (2025) §22.2.7.2 steps 1–8.
The incoming slot only witnesses the brand. Reread flags and
matcher after Get and numeric conversion, either of which can
change the ordinary state. The conversion additionally returns the
updated internal slots. This engine handles normal conversions,
ordinary lastIndex Get and supported non-Unicode matchers. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReload
open Values (Number Text)
open RegExpRecompile (Memory Slots)
open RegExpCore (commit Committed AnswerId supported commit_iff)
open RegExpExec (lastKey)
open RegExpContext (Rule search_iff)
open RegExpUnit (expose accept_exposed)
variable {α S : Type}

structure Engine (α S : Type) where
  io : RegExpUnit.Ops S
  numeric : Memory α S → Value → Option (Number × Memory α S)
  rule : α → Option Rule

variable {e : Engine α S} {m : Memory α S} {i : ObjectId} {s : Text}

def resume (e : Engine α S) (m : Memory α S) (i : ObjectId) (s : Text) (n : Number) :
    Option (Outcome S AnswerId) := do
  let slots ← m.slots i
  let p ← e.rule slots.matcher
  if supported p.header s then commit e.io p.header s i (p.search s n) m.heap else none

def Resumed (e : Engine α S) (m : Memory α S) (i : ObjectId) (s : Text) (n : Number)
    (out : Outcome S AnswerId) :=
  ∃ slots p r, m.slots i = some slots ∧ e.rule slots.matcher = some p ∧
    supported p.header s = true ∧ p.Selected s n r ∧ Committed e.io p.header s i r m.heap out

theorem resume_iff : resume e m i s n = some out ↔ Resumed e m i s n out := by
  constructor
  · intro ok
    unfold resume at ok
    obtain ⟨slots,current,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨p,code,done⟩ := Assign.bind_some_iff.mp tail
    split at done
    next yes =>
      have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1).2
      exact ⟨slots,p,_,current,code,yes,RegExpContext.search_iff.mp rfl,(commit_iff small).mp done⟩
    next => cases done
  · rintro ⟨slots,p,r,current,code,yes,selected,done⟩
    have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1).2
    rw [resume,current]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [code]
    simp only [Option.bind_some]
    rw [ite_eq_left yes,RegExpContext.search_iff.mpr selected]
    exact (commit_iff small).mpr done

def run (e : Engine α S) (m : Memory α S) (i : ObjectId) (s : Text) :
    Option (Outcome S AnswerId) := do
  let _ ← m.slots i
  let (.normal v,h) ← get e.io.getter m.heap i lastKey (.object i) e.io.fuel | none
  let (n,t) ← e.numeric {m with heap := h} v
  resume e t i s n

def Ran (e : Engine α S) (m : Memory α S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  ∃ old v h n t, m.slots i = some old ∧
    Get e.io.getter m.heap i lastKey (.object i) e.io.fuel (.normal v,h) ∧
    e.numeric {m with heap := h} v = some (n,t) ∧ Resumed e t i s n out

theorem reload (prior : m.slots i = some old)
    (read : Get e.io.getter m.heap i lastKey (.object i) e.io.fuel (.normal v,h))
    (effect : e.numeric {m with heap := h} v = some (n,t)) :
    run e m i s = resume e t i s n := by
  rw [run,prior]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [get_iff.mp read]
  simp only [Option.bind_some]
  rw [effect]
  rfl

theorem run_iff : run e m i s = some out ↔ Ran e m i s out := by
  constructor
  · intro ok
    unfold run at ok
    obtain ⟨old,prior,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,read,tail⟩ := Assign.bind_some_iff.mp tail
    split at tail
    next =>
      obtain ⟨⟨n,t⟩,effect,done⟩ := Assign.bind_some_iff.mp tail
      exact ⟨old,_,_,n,t,prior,get_iff.mpr read,effect,resume_iff.mp done⟩
    next => cases tail
  · rintro ⟨_,_,_,_,_,prior,read,effect,done⟩
    rw [reload prior read effect]
    exact resume_iff.mpr done

theorem deterministic (a : Ran e m i s x) (b : Ran e m i s y) : x = y :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpReload
