import JSourceCallOrderLoop

/-!
Preserve the ordered requests when the function boundary restores
the caller's receiver and frames. The invoke precedes every loop test
inside the body.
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

theorem finish {body : Action Unit} (h : Logged (Flow.expand m) body s (.error (.ret x)) t xs) :
    Logged (Flow.expand m) (Flow.Act.finishCall body) s (.ok x) t xs := by
  rw [Flow.Act.finishCall,← List.append_nil xs]
  exact h.bind .done

theorem enter {frame : Flow.Frame} {reply : Reply} {body : Action Flow.Val}
    (h : Logged (Flow.expand m) body ⟨s.heap,[frame],subject⟩ reply t xs) :
    Logged (Flow.expand m) (Flow.Act.enter frame subject body) s reply {s with heap := t.heap} xs := by
  rw [Flow.Act.enter,← List.append_nil xs]
  exact .read (.write (h.bind (.read (.write .done))))

theorem executed :
    Logged (Flow.expand m) (Flow.functionBody m (Pipe.decl i p) subject vs)
      s (.ok (Param.result p.cmds vs)) s
      (loops (localState s subject) (GuardInput.actual vs) p.cmds) := by
  have done := finish (instructions_run (m := m) (s := localState s subject)
    (cmds := p.cmds) (x := GuardInput.actual vs))
  rw [Param.result,← Param.normal]
  have wrapped := enter (s := s) (subject := subject)
    (frame := Flow.Env.params ["x"] [GuardInput.actual vs]) done
  cases vs <;> exact wrapped

theorem invoked (row : Pipe.Row m cs i p) :
    Logged (Flow.expand m) (Flow.call m (Pipe.label i) vs subject)
      s (.ok (Param.result p.cmds vs)) s
      ((.invoke (i+1) subject vs,s) :: loops (localState s subject) (GuardInput.actual vs) p.cmds) := by
  rw [Flow.call,row.name]
  apply Logged.send
  rw [Flow.expand,row.code]
  exact executed

def trace (s : Flow.World) (events : List Event) : List Point :=
  events.flatMap fun a => a.points s

theorem execute_all (m : Flow.Module) (cs : Flow.Contracts) (s : Flow.World) (x : Flow.Val) :
    (∀ q n i, Pipe.Linked m cs i (terms q) →
      Logged (Flow.expand m) (CallTree.run m x i q) s (.ok (value x q)) s (trace s (events n i x q))) ∧
    (∀ args n i, Pipe.Linked m cs i (declarations args) →
      Logged (Flow.expand m) (gather m x i args) s (.ok (values x args)) s (trace s (uses n i x args))) := by
  refine mutual_induction (fun _ _ _ => .done) ?_ (fun _ _ _ => .done) ?_
  · intro p args ih n i linked
    rw [terms] at linked
    have row : Pipe.Row m cs i p := linked (j := 0) rfl
    rw [CallTree.run,events,trace,List.flatMap_append,List.flatMap_singleton,value]
    exact act (ih (n+2) _ linked.tail) (invoked row)
  · intro q args first tail n i linked
    rw [declarations] at linked
    obtain ⟨l,r⟩ := split_table linked
    rw [gather,uses,trace,List.flatMap_append]
    exact act (first n _ l) (done_after (tail (endAt n q) _ r) .done)

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.finish
#print axioms JsProof.JSCert.Source.CallOrder.enter
#print axioms JsProof.JSCert.Source.CallOrder.executed
#print axioms JsProof.JSCert.Source.CallOrder.invoked
#print axioms JsProof.JSCert.Source.CallOrder.execute_all
