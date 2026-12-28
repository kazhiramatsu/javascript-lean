import Test262IteratorGuardChecks

/-!
A complete accepted execution either observes all checks or stops at
the first mismatch. A mismatch has a source-command prefix, the exact
operands, the retained heap and the initial discrepancy evidence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)
open IteratorPlan (staticRead iterProto hidden)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)

def run (ed : Edition) (s : State) : List Cmd → Option (Verdict × State)
  | [] => some (.pass,s)
  | c::cs => do
    let (v,t) ← command ed s c
    match v with
    | .pass => run ed t cs
    | .fails issue => return (.fails issue,t)

inductive Trace (ed : Edition) : State → List Cmd → Verdict → State → Prop
  | done : Trace ed s [] .pass s
  | stop (bad : Step ed s (.fails issue) t c) : Trace ed s (c::cs) (.fails issue) t
  | next (ok : Step ed s .pass t c) (rest : Trace ed t cs verdict z) : Trace ed s (c::cs) verdict z

variable {ed : Edition} {s z : State} {c : Cmd} {cs : List Cmd} {why : Issue} {v : Verdict}

theorem Trace.run_iff : run ed s cs = some (v,z) ↔ Trace ed s cs v z := by
  constructor
  · intro ok
    induction cs generalizing s with
    | nil => cases ok;exact .done
    | cons c cs ih =>
      obtain ⟨⟨u,t⟩,first,rest⟩ := unpack ok
      cases u with
      | pass => exact .next (command_iff.mp first) (ih rest)
      | fails => cases rest;exact .stop (command_iff.mp first)
  · intro ok
    induction ok with
    | done => rfl
    | stop fail => exact repack (command_iff.mpr fail) rfl
    | next first _ rest => exact repack (command_iff.mpr first) rest

theorem Trace.unique {v' t} (a : Trace ed s cs v z) (b : Trace ed s cs v' t) : v = v' ∧ z = t := by
  have eq := Option.some.inj ((Trace.run_iff.mpr a).symm.trans (Trace.run_iff.mpr b))
  cases eq
  exact ⟨rfl,rfl⟩

theorem failed_step (bad : Step ed s (.fails why) z c) :
    ∃ r out, c = .check r (some "RangeError") ∧ Executed ed s r out ∧
      diagnose r (some "RangeError") out = some (.fails why) ∧ z.heap = out.2 := by
  cases c <;> try cases bad.1
  obtain ⟨out,op,actual,rfl⟩ := bad
  cases (mismatch actual).2.1
  exact ⟨_,out,rfl,op,actual,rfl⟩

def Witness (ed : Edition) (s : State) (cs : List Cmd) (issue : Issue) (z : State) :=
  ∃ prior action tail t out,
    cs = prior ++ .check action (some "RangeError") :: tail ∧
    Trace ed s prior .pass t ∧ Executed ed t action out ∧
    diagnose action (some "RangeError") out = some (.fails issue) ∧ z.heap = out.2

theorem Trace.witness (bad : Trace ed s cs (.fails why) z) : Witness ed s cs why z := by
  induction cs generalizing s with
  | nil => cases bad
  | cons c cs ih =>
    cases bad with
    | stop issue =>
      obtain ⟨r,out,rfl,op,reason,heap⟩ := failed_step issue
      exact ⟨[],r,cs,s,out,rfl,.done,op,reason,heap⟩
    | next first rest =>
      obtain ⟨initial,r,more,t,out,eq,earlier,op,reason,heap⟩ := ih rest
      rw [eq]
      exact ⟨c::initial,r,more,t,out,rfl,.next first earlier,op,reason,heap⟩

theorem Witness.actual (observed : Witness ed s cs why z) :
    ∃ r v t, Executed ed t r (v,z.heap) ∧ r.large = true ∧
      exact (v,z.heap) why.actual = true ∧ exact (v,z.heap) (some "RangeError") = false := by
  obtain ⟨_,r,_,t,⟨v,h⟩,_,_,op,bad,result⟩ := observed
  rw [result]
  obtain ⟨wrong,_,large,yes⟩ := mismatch bad
  exact ⟨_,_,_,op,large,yes,wrong⟩

theorem Trace.exclusive {t : State} (bad : Trace ed s cs (.fails why) z) :
    ¬Trace ed s cs .pass t := by
  intro ok
  cases (bad.unique ok).1
end JsProof.Test262.IteratorGuard
