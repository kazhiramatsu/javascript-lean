import JSourceCallVisitBody

/-!
Number each closure in declaration order. Keep events in activation
order, after all the operands. The labels identify occurrences even
when the same declaration appears at several call sites.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallVisit
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open CallTree
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
variable {q r : Code} {args more : List Code}
  {left right text : CallTree.Text} {sources : List CallTree.Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}
variable {id : Nat} {subject : Flow.Val} {vs : List Flow.Val} {op : Flow.Request}
  {jump : Bool} {cmd : Param.Command} {cmds : List Param.Command}

structure Event where
  number : Nat
  record : Site

def Event.request (e : Event) : Flow.Request :=
  .invoke (e.number+1) .undef e.record.inputs

mutual
def events (n i : Nat) (x : Flow.Val) : Code → List Event
  | .input => []
  | .call p args => uses (n+2) (i+1) x args ++ [⟨i,callSite n x p args⟩]
def uses (n i : Nat) (x : Flow.Val) : List Code → List Event
  | [] => []
  | q :: rest => events n i x q ++ uses (endAt n q) (i + (terms q).length) x rest
end

theorem projected (x : Flow.Val) :
    (∀ q n i, (events n i x q).map Event.record = sites n x q) ∧
    (∀ args n i, (uses n i x args).map Event.record = CallTree.children n x args) := by
  refine mutual_induction (fun _ _ => rfl) ?_ (fun _ _ => rfl) ?_
  · intro p args ih n i
    rw [events,List.map_append,sites,ih]
    rfl
  · intro q args first tail n i
    rw [uses,List.map_append,CallTree.children,first,tail]

theorem numbers (x : Flow.Val) :
    (∀ q n i, ((events n i x q).map Event.number).Perm (List.range' i (terms q).length)) ∧
    (∀ args n i, ((uses n i x args).map Event.number).Perm
      (List.range' i (declarations args).length)) := by
  refine mutual_induction (fun _ _ => .refl _) ?_ (fun _ _ => .refl _) ?_
  · intro p args ih n i
    rw [events,List.map_append,terms,List.length_cons,List.range'_succ]
    exact List.perm_append_comm.trans (.cons i (ih _ _))
  · intro q args first tail n i
    rw [uses,List.map_append,declarations,List.length_append,← List.range'_append,Nat.one_mul]
    exact (first _ _).append (tail _ _)

theorem unique (q : Code) (n i : Nat) (x : Flow.Val) :
    ((events n i x q).map Event.number).Nodup :=
  ((numbers x).1 q n i).nodup_iff.mpr (List.nodup_range' 1)

theorem labelled (x : Flow.Val) :
    (∀ q n i, Pipe.Linked m cs i (terms q) →
      ∀ a ∈ events n i x q, Pipe.Row m cs a.number a.record.source) ∧
    (∀ args n i, Pipe.Linked m cs i (declarations args) →
      ∀ a ∈ uses n i x args, Pipe.Row m cs a.number a.record.source) := by
  refine mutual_induction (fun _ _ _ _ h => by cases h) ?_ (fun _ _ _ _ h => by cases h) ?_
  · intro p args ih n i linked a mem
    rw [events] at mem
    rw [terms] at linked
    rcases List.mem_append.mp mem with early|last
    · exact ih _ _ linked.tail _ early
    · obtain rfl := List.mem_singleton.mp last
      exact linked (j := 0) rfl
  · intro q args first tail n i linked a mem
    rw [uses] at mem
    rw [declarations] at linked
    obtain ⟨firstRow,tailRows⟩ := split_table linked
    exact (List.mem_append.mp mem).elim (first _ _ firstRow a) (tail _ _ tailRows a)

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.projected
#print axioms JsProof.JSCert.Source.CallVisit.numbers
#print axioms JsProof.JSCert.Source.CallVisit.unique
#print axioms JsProof.JSCert.Source.CallVisit.labelled
