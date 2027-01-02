import JSourceCallOrderPrefix

/-!
A refusal is located at a real request transition. The earlier VM
prefix satisfies the rule. Looking back through that prefix including
the violating transition identifies the corresponding function.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallOrder
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open CallTree
open CallVisit
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
variable {q r : Code} {args more : List Code}
  {left right text : CallTree.Text} {sources : List CallTree.Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}
variable {id : Nat} {subject : Flow.Val} {vs : List Flow.Val} {op : Flow.Request}
  {jump : Bool} {cmd : Param.Command} {cmds : List Param.Command}
open Flow (Request World Reply Action)
variable {A B : Type} {a : A} {b : B} {u : World}
  {xs ys : List Point} {plan : Action A} {next : A → Action B}

variable {accepts : Rule} {a b : Probe}

structure First (accepts : Rule) (q : Code) (n : Nat) (x : Flow.Val)
    (s : World) (a : Probe) : Prop where
  indexed : a.owner ∈ events n 0 x q
  denied : accepts a.request a.state = false
  step : ∃ prior later c d,
    Journal (Flow.expand (moduleFor q)) (initial q x s) prior c ∧
    stamp c = some (point a) ∧ Flow.VM.step (Flow.expand (moduleFor q)) c = .more d ∧
    Journal (Flow.expand (moduleFor q)) d later (terminal q x s) ∧
    (∀ item ∈ prior, accepts item.1 item.2 = true) ∧
    ((prior ++ [point a]).filter invocation).getLast? = some (a.owner.request,s)

theorem first (failed : scan accepts n q x s = some a) : First accepts q n x s a := by
  obtain ⟨mem,no,_⟩ := first_failure failed
  obtain ⟨_,prior,later,eq,all⟩ := CallVisit.first_iff.mp failed
  have log : emitted q n x s = prior.map point ++ point a :: later.map point := by
    rw [emitted,eq,List.map_append,List.map_cons]
  obtain ⟨c,d,before,marked,edge,after⟩ := (machine q n x s).split_at log
  refine ⟨(member.mp mem).1,no,_,_,c,d,before,marked,edge,after,?_,latest eq⟩
  intro pt hit
  obtain ⟨probe,member,rfl⟩ := List.mem_map.mp hit
  exact all probe member

def Boundary (accepts : Rule) (a : Probe) (s : World) (earlier : List Point) :=
  (∀ item ∈ earlier, accepts item.1 item.2 = true) ∧ accepts a.request a.state = false ∧
    ((earlier ++ [point a]).filter invocation).getLast? = some (a.owner.request,s)

theorem First.layout (h : First accepts q n x s a) :
    ∃ pre post, emitted q n x s = pre ++ point a :: post ∧ Boundary accepts a s pre := by
  obtain ⟨pre,post,c,d,early,marked,edge,late,all,owner⟩ := h.step
  have one := Journal.next edge late
  rw [marked] at one
  have eq := ((journal n _).mp (early.append one)).1
  exact ⟨pre,post,eq.symm,all,h.denied,owner⟩

theorem same_violation (l : Boundary accepts a s xs) (r : Boundary accepts b s ys)
    {tail rest : List Point} (eq : xs ++ point a :: tail = ys ++ point b :: rest) :
    xs = ys ∧ point a = point b := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,same,eq⟩|⟨extra,same,eq⟩
  · cases extra with
    | nil => exact ⟨(same.trans (List.append_nil _)).symm,(List.cons.inj eq).1⟩
    | cons h t =>
      have hit : point a ∈ ys := by
        rw [same,(List.cons.inj eq).1]
        exact List.mem_append_right _ (.head _)
      exact False.elim (Bool.false_ne_true (l.2.1.symm.trans (r.1 _ hit)))
  · cases extra with
    | nil => exact ⟨same.trans (List.append_nil _),(List.cons.inj eq).1.symm⟩
    | cons h t =>
      have hit : point b ∈ xs := by
        rw [same,(List.cons.inj eq).1]
        exact List.mem_append_right _ (.head _)
      exact False.elim (Bool.false_ne_true (r.2.1.symm.trans (l.1 _ hit)))

theorem First.unique (l : First accepts q n x s a) (r : First accepts q n x s b) : a = b := by
  obtain ⟨early,_,one,left⟩ := l.layout
  obtain ⟨late,_,two,right⟩ := r.layout
  obtain ⟨same,entry⟩ := same_violation left right (one.symm.trans two)
  have owner := left.2.2
  rw [same,entry,right.2.2] at owner
  have hit := (Prod.mk.inj (Option.some.inj owner)).1.symm
  have eq := by_number l.indexed r.indexed (Nat.succ.inj (Flow.Request.invoke.inj hit).1)
  cases a
  cases b
  simp only [point,Prod.mk.injEq] at entry
  rw [entry.1,entry.2]
  congr

theorem first_iff : scan accepts n q x s = some a ↔ First accepts q n x s a := by
  refine ⟨first,fun h => ?_⟩
  cases result : scan accepts n q x s with
  | some b => exact congrArg some ((first result).unique h)
  | none =>
    obtain ⟨pre,post,eq,_⟩ := h.layout
    have mem : point a ∈ emitted q n x s := eq.symm ▸ List.mem_append_right pre (.head _)
    obtain ⟨b,member,atPoint⟩ := List.mem_map.mp mem
    have seen := (candidates_iff (s := s) (q := q) (x := x) (op := a.request)
      (t := a.state) n).mpr ⟨b,member,Prod.mk.inj atPoint⟩
    exact False.elim (Bool.false_ne_true (h.denied.symm.trans (clear.mp result _ _ seen)))

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.first
#print axioms JsProof.JSCert.Source.CallOrder.First.layout
#print axioms JsProof.JSCert.Source.CallOrder.same_violation
#print axioms JsProof.JSCert.Source.CallOrder.First.unique
#print axioms JsProof.JSCert.Source.CallOrder.first_iff
