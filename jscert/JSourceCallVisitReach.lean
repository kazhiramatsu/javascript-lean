import JSourceCallVisitEvents

/-!
All and only the reachable requests, including the tests that run
inside each activation. This is an equivalence for the operational
Visits relation on the original plan and expansion.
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

open Flow (Visits Request)

def Event.hit (event : Event) (s : Flow.World) (op : Request) (t : Flow.World) :=
  op = event.request ∧ t = s ∨
    Tests (localState s .undef) (GuardInput.actual event.record.inputs) event.record.source.cmds op t

def Reached (log : List Event) (s : Flow.World) (op : Request) (t : Flow.World) :=
  ∃ event ∈ log, Event.hit event s op t

theorem reached_append (xs ys : List Event) : Reached (xs ++ ys) s op t ↔
    Reached xs s op t ∨ Reached ys s op t := by
  constructor
  · rintro ⟨e,mem,h⟩
    exact (List.mem_append.mp mem).imp (fun l => ⟨_,l,h⟩) (fun r => ⟨_,r,h⟩)
  · rintro (⟨e,h,seen⟩|⟨e,h,seen⟩)
    · exact ⟨_,List.mem_append_left _ h,seen⟩
    · exact ⟨_,List.mem_append_right _ h,seen⟩

theorem reached_last (event : Event) : Reached [event] s op t ↔ event.hit s op t :=
  ⟨fun ⟨_,mem,h⟩ => List.mem_singleton.mp mem ▸ h, fun h => ⟨event,.head _,h⟩⟩

theorem visits (m : Flow.Module) (cs : Flow.Contracts) (x : Flow.Val)
    (s : Flow.World) (op : Request) (t : Flow.World) :
    (∀ q n i, Pipe.Linked m cs i (terms q) →
      (Visits (Flow.expand m) (CallTree.run m x i q) s op t ↔ Reached (events n i x q) s op t)) ∧
    (∀ args n i, Pipe.Linked m cs i (declarations args) →
      (Visits (Flow.expand m) (gather m x i args) s op t ↔ Reached (uses n i x args) s op t)) := by
  refine mutual_induction ?_ ?_ ?_ ?_
  · exact fun _ _ _ => ⟨fun h => False.elim (no_done h),fun ⟨_,mem,_⟩ => by cases mem⟩
  · intro p args ih n i linked
    rw [terms] at linked
    have row : Pipe.Row m cs i p := linked (j := 0) rfl
    have earlyRun := (guarded m cs s x).2 args (i+1) linked.tail
    rw [CallTree.run,at_action earlyRun.erase,events,reached_append,reached_last,site row,
      ih _ _ linked.tail]
    rfl
  · exact fun _ _ _ => ⟨fun h => False.elim (no_done h),fun ⟨_,mem,_⟩ => by cases mem⟩
  · intro q args first rest n i linked
    rw [declarations] at linked
    obtain ⟨early,late⟩ := split_table linked
    have earlyRun := (guarded m cs s x).1 q i early
    have lateRun := (guarded m cs s x).2 args _ late
    rw [gather,at_action earlyRun.erase,at_action lateRun.erase,Flow.Act.pure,or_iff_left no_done,
      uses,reached_append,first _ _ early,rest _ _ late]

theorem all_requests (q : Code) (x : Flow.Val) (n : Nat)
    (s : Flow.World) (op : Request) (t : Flow.World) :
    Visits (Flow.expand (moduleFor q)) (program q x) s op t ↔ Reached (events n 0 x q) s op t :=
  (visits _ _ x s op t).1 _ _ _ (Pipe.linked (terms q))

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.reached_append
#print axioms JsProof.JSCert.Source.CallVisit.reached_last
#print axioms JsProof.JSCert.Source.CallVisit.visits
#print axioms JsProof.JSCert.Source.CallVisit.all_requests
