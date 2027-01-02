import JSourceCallOrderRun

/-!
Exact ordered requests of one command. The loop first asks whether
the parameter is truthy and asks again only after storing false.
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

theorem act (first : Logged (Flow.expand m) plan s (.ok a) u xs)
    (last : Logged (Flow.expand m) (next a) u (.ok b) t ys) :
    Logged (Flow.expand m) (Flow.Act.bind plan next) s (.ok b) t (xs ++ ys) := by
  unfold Flow.Act.bind
  exact first.bind last

theorem done_after (first : Logged (Flow.expand m) plan s (.ok a) t xs)
    (last : Logged (Flow.expand m) (next a) t (.ok b) t []) :
    Logged (Flow.expand m) (Flow.Act.bind plan next) s (.ok b) t xs := by
  simpa only [List.append_nil] using act first last

theorem probe :
    Logged (Flow.expand m) (Flow.expand m (Param.request jump false)) (Param.state s x)
      (.ok .undef) (Param.state s (Param.after x))
      (if Flow.truth x then [(Param.request jump false,Param.state s (Flow.flag false))] else []) := by
  have off : Logged (Flow.expand m) (Flow.expand m (Param.request jump false))
      (Param.state s (Flow.flag false)) (.ok .undef) (Param.state s (Flow.flag false)) [] :=
    .read .done
  change Logged _ (.read _) _ _ _ _
  apply Logged.read
  change Logged _ (branch m jump (Flow.truth x)) _ _ _ _
  unfold Param.after
  cases test : Flow.truth x with
  | false => exact .done
  | true =>
    cases jump <;> exact .read (.write (.read (.write (.read (.write (.request off .done))))))

theorem command_run :
    Logged (Flow.expand m) (Flow.exec m (Param.flow cmd)) (Param.state s x)
      (.ok ()) (Param.state s (Param.value cmd x))
      (match cmd with | .write _ => [] | .reset jump => probes s x jump) := by
  cases cmd with
  | write bit => exact .read (.write .done)
  | reset jump =>
    change Logged _ (Flow.Act.bind (.send (Param.request jump false))
      (fun _ => Flow.Act.pure ())) _ _ _ _
    exact done_after probe.send .done

theorem instructions_run :
    Logged (Flow.expand m) (Flow.execList m (Param.instructions cmds)) (Param.state s x)
      (.error (.ret (Param.compute cmds x))) (Param.state s (Param.compute cmds x))
      (loops s x cmds) := by
  induction cmds generalizing x with
  | nil => exact .read .done
  | cons cmd cmds ih =>
    change Logged _ (Flow.execList m (Param.flow cmd :: Param.instructions cmds)) _ _ _ _
    rw [Flow.execList,Flow.Act.bind]
    have first := command_run (m := m) (cmd := cmd) (s := s) (x := x)
    cases cmd <;> exact first.bind ih

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.act
#print axioms JsProof.JSCert.Source.CallOrder.done_after
#print axioms JsProof.JSCert.Source.CallOrder.probe
#print axioms JsProof.JSCert.Source.CallOrder.command_run
#print axioms JsProof.JSCert.Source.CallOrder.instructions_run
