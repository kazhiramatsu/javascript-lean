import Test262IteratorProposalInheritedRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalInherited
open Objects
open IteratorTrace (Memory data nextFn)
open IteratorProposalSteps (closeFn history events)
open IteratorProposalClosing (Began counter readAt Observed)
open IteratorPlan (static_get)
open GeneratorMeta (guarded)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.Proposal.Group (Resumed resumed)

theorem completed {h} (ok : ended h = true) : h.extra.phase = .completed := by
  unfold ended at ok
  cases phase : h.extra.phase <;> rw [phase] at ok <;> first | rfl | cases ok

def Tested (table : Table) (h : Memory) (q : Test) (u : Memory) :=
  ∃ leaf f t status,
    table.lookup q.className = some leaf ∧ Began leaf.body leaf.ctor h q.start f t ∧
    f.record.iterator = f.source ∧ f.record.method = .object leaf.fn ∧
    readAt t returnKey f.source closeFn ∧ readAt t nextKey f.helper nextFn ∧
    Resumed (machine leaf f) t f.saved .next (none,status,u) ∧
    (data u).invalid = false ∧ u.extra.phase = .completed ∧
    history u = events leaf.decl.code ++ history h ∧
    counter h .close = counter u .close ∧ counter u .close = q.calls ∧
    Observed (.throws q.error) (status,u)

theorem tested {table h q u} (ok : runOne table h q = some u) : Tested table h q u := by
  unfold runOne at ok
  obtain ⟨leaf,look,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨f,t⟩,opened,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,methods,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨saved,status,g⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases saved with
  | some => cases ok
  | none =>
    obtain ⟨_,clean,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,obs,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    obtain ⟨self,fn,close,call⟩ := of_decide_eq_true (guarded methods)
    obtain ⟨valid,done,trace,unchanged,count⟩ := of_decide_eq_true (guarded clean)
    exact ⟨leaf,f,t,status,look,IteratorProposalClosing.began opened,self,fn,
      static_get close,static_get call,resumed ran,valid,completed done,trace,unchanged,count,
      IteratorProposalClosing.observed (guarded obs)⟩

inductive Runs (table : Table) : Memory → List Test → Memory → Prop where
  | nil : Runs table h [] h
  | cons : Tested table h q t → Runs table t qs u → Runs table h (q::qs) u

theorem ran {table h qs u} (ok : run table h qs = some u) : Runs table h qs u := by
  induction qs generalizing h with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨_,one,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (tested one) (ih tail)

def Verified (p : Program) :=
  ∃ cls h table t u, Base cls h ∧ Classes cls h p.leaves table t ∧ Runs table t p.tests u

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases out : execute p with
  | none => rw [out] at ok; cases ok
  | some u =>
    unfold execute at out
    obtain ⟨⟨cls,h⟩,parent,out⟩ := Assign.bind_some_iff.mp out
    obtain ⟨⟨table,t⟩,children,out⟩ := Assign.bind_some_iff.mp out
    exact ⟨cls,h,table,t,u,based parent,declared children,ran out⟩

end JsProof.Test262.IteratorProposalInherited
