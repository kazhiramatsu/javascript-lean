import JSourceCallOrderBody

/-!
The finite list computed by CallVisit is exactly the request log
emitted by the VM. This preserves order, multiplicity, and the world
at each request for every complete machine execution.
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

abbrev State := Flow.VM.Config World Request Reply Reply

def point (a : Probe) : Point := (a.request,a.state)

def initial (q : Code) (x : Flow.Val) (s : World) : State :=
  Flow.VM.start (program q x) s

def terminal (q : Code) (x : Flow.Val) (s : World) : State :=
  Flow.VM.start (.done (.ok (value x q))) s

def emitted (q : Code) (n : Nat) (x : Flow.Val) (s : World) :=
  (candidates q n x s).map point

theorem emitted_eq (q : Code) (n : Nat) (x : Flow.Val) (s : World) :
    emitted q n x s = trace s (events n 0 x q) := by
  simp [emitted,candidates,trace,List.map_flatMap,List.map_map,point,Function.comp_def]

theorem complete (q : Code) (n : Nat) (x : Flow.Val) (s : World) :
    Logged (Flow.expand (moduleFor q)) (program q x) s (.ok (value x q)) s
      (emitted q n x s) := by
  rw [emitted_eq]
  exact (execute_all _ _ s x).1 q n _ (Pipe.linked _)

theorem machine (q : Code) (n : Nat) (x : Flow.Val) (s : World) :
    Journal (Flow.expand (moduleFor q)) (initial q x s) (emitted q n x s) (terminal q x s) :=
  journal_iff.mpr (complete _ _ _ _)

theorem journal (n : Nat) (reply : Reply) :
    Journal (Flow.expand (moduleFor q)) (initial q x s) xs (Flow.VM.start (.done reply) t) ↔
      xs = emitted q n x s ∧ reply = .ok (value x q) ∧ t = s := by
  constructor
  · intro path
    obtain ⟨events,result,last⟩ := (complete q n x s).unique path
    exact ⟨events.symm,result.symm,last.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact machine _ _ _ _

theorem every_run (n : Nat) (reply : Reply) :
    Flow.VM.Trace (Flow.expand (moduleFor q)) (initial q x s) (Flow.VM.start (.done reply) t) ↔
      Journal (Flow.expand (moduleFor q)) (initial q x s) (emitted q n x s)
        (Flow.VM.start (.done reply) t) := by
  constructor
  · intro path
    obtain ⟨_,h⟩ := traced.mp path
    exact (journal _ _).mpr ⟨rfl,((journal n _).mp h).2⟩
  · exact Journal.trace

theorem not_address_dependent (q : Code) (n i : Nat) (x : Flow.Val) (s : World) :
    emitted q n x s = emitted q i x s :=
  ((journal i _).mp (machine q n x s)).1

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.emitted_eq
#print axioms JsProof.JSCert.Source.CallOrder.complete
#print axioms JsProof.JSCert.Source.CallOrder.machine
#print axioms JsProof.JSCert.Source.CallOrder.journal
#print axioms JsProof.JSCert.Source.CallOrder.every_run
#print axioms JsProof.JSCert.Source.CallOrder.not_address_dependent
