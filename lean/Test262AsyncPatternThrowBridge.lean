import Test262AsyncPatternThrowStop
import Test262AsyncPatternThrowReplay

/-!
Project the parameter-only semantics to the shared synchronous Script
model. This includes the entire assertion sequence and the effect on
the heap and on outer variables after leaving the parameter environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Action dispatch expression usePattern scope normal_bind
  Sequence entryState initial publishHolder)

theorem dispatch_eq (p : Program) (s : Store) :
    (dispatch false p.call).run s =
    (expression "" p.argument >>= usePattern false p.call).run s := by
  rcases p with ⟨_,form,_,_,_,_,_,_⟩
  cases form <;> rfl

theorem enter_eq (p : Program) (v : Val) (s : Store) :
    (usePattern false p.call v).run s =
    (scope p.call >>= fun _ => callBody p v).run (s.push .invoked) := by
  rcases p with ⟨_,form,_,_,_,_,_,_⟩
  cases form <;> rfl

theorem Stopped.executed {p : Program} {t : Store} (h : Stopped p t) :
    ∃ start receiver,
      Sequence initial (entryState p.call) p.setup start ∧
      (publishHolder p.form.site).run start = some (.ok (),receiver) ∧
      (dispatch false p.call).run receiver = some (.error p.expected,t) := by
  obtain ⟨v,s,pre,stopped⟩ := h
  obtain ⟨start,receiver,before,setup,owner,arg,entered⟩ := pre.path
  refine ⟨start,receiver,setup,owner,?_⟩
  rw [dispatch_eq,normal_bind arg,enter_eq,normal_bind entered]
  exact call_abrupt.mpr stopped

structure Execution (p : Program) (t : Store) : Prop where
  halted : Stopped p t
  observations : Observations p t

theorem Execution.shared {p : Program} {t : Store} (h : Execution p t) :
    Destructuring.Execution false p.call (finalState p t) := by
  obtain ⟨start,receiver,setup,owner,failed⟩ := h.halted.executed
  exact ⟨start,receiver,mark t,outer t,setup,owner,.caught failed,rfl,h.observations.replay⟩

theorem Execution.unique {p : Program} {s t : Store} (h : Execution p s)
    (other : Execution p t) : s = t :=
  Option.some.inj ((interrupted_iff.mpr h.halted).symm.trans
    (interrupted_iff.mpr other.halted))

theorem Execution.shared_unique {p : Program} {s t : Store} (h : Execution p s)
    (other : Destructuring.Execution false p.call t) : t = finalState p s :=
  other.unique h.shared

theorem observed_state (p : Program) (s : Store) :
    let t := finalState p s
    t.globals = s.globals ∧ t.heap = s.heap ∧ t.locals = [] ∧
    t.checks = s.checks + (p.checks.length+1) ∧
    t.history = List.replicate (p.checks.length+1) Destructuring.Event.asserted ++ s.history := by
  obtain ⟨g,h,l,c,r⟩ := recorded_state p.checks.length (outer s)
  refine ⟨g,h,l,?_,?_⟩
  · rw [finalState,c]
    change s.checks + 1 + p.checks.length = _
    rw [Nat.add_assoc,Nat.add_comm 1 p.checks.length]
  · rw [finalState,r,List.replicate_succ',List.append_assoc]
    rfl

end JsProof.Test262.AsyncPatternThrow
