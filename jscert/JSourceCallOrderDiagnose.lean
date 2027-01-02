import JSourceCallOrderFirst
import JSourceCallOrderLabels

/-!
Diagnostics retain the violating request, the zero-based request index
in the actual VM log, and the exact argument path. The path addresses
the owning call, including for a violation inside a loop test.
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

variable {accepts : Rule} {a : Probe} {path : List Nat}

def earlier (accepts : Rule) (q : Code) (n : Nat) (x : Flow.Val) (s : World) :=
  (emitted q n x s).takeWhile fun p => accepts p.1 p.2

def locate (text : CallTree.Text) (a : Probe) :=
  pathFor text (a.owner.number+1)

theorem First.indexed_step (h : First accepts q n x s a) :
    ∃ later c d, Journal (Flow.expand (moduleFor q)) (initial q x s) (earlier accepts q n x s) c ∧
      stamp c = some (point a) ∧ Flow.VM.step (Flow.expand (moduleFor q)) c = .more d ∧
      Journal (Flow.expand (moduleFor q)) d later (terminal q x s) ∧
      Boundary accepts a s (earlier accepts q n x s) := by
  obtain ⟨pre,post,c,d,early,marked,edge,late,all,owner⟩ := h.step
  have one := Journal.next edge late
  rw [marked] at one
  have eq := ((journal n _).mp (early.append one)).1
  change pre ++ point a :: post = emitted q n x s at eq
  have start : earlier accepts q n x s = pre := by
    rw [earlier,← eq,List.takeWhile_append_of_pos all,List.takeWhile_cons]
    simp [point,h.denied]
  rw [start]
  exact ⟨post,c,d,early,marked,edge,late,all,h.denied,owner⟩

theorem First.position (h : First accepts q n x s a) :
    (emitted q n x s)[(earlier accepts q n x s).length]? = some (point a) := by
  obtain ⟨post,c,d,before,marked,edge,after,_⟩ := h.indexed_step
  have one := Journal.next edge after
  rw [marked] at one
  have eq := ((journal n _).mp (before.append one)).1
  rw [← eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem refused :
    check accepts n x s text = .refused a ↔
      ∃ q, CallTree.parse text = some q ∧ First accepts q n x s a := by
  rw [refused_iff]
  exact exists_congr fun _ => and_congr Iff.rfl CallOrder.first_iff

theorem location (failed : check accepts n x s text = .refused a) :
    ∃ path args, locate text a = some path ∧
      atPath text path = some (.call a.owner.record.source.text (spellings args)) ∧
      a.owner.record.inputs = values x args := by
  obtain ⟨q,parsed,h⟩ := refused.mp failed
  exact text_event_path parsed h.indexed

theorem diagnosis (cfg : Input) (entry : Nested.Entry st cx n x)
    (failed : check accepts n x s text = .refused a) :
    ∃ q post path args, CallTree.parse text = some q ∧
      Nested.ReturnsAt cfg st cx (expression q) post (value x q) ∧
      Linked q n x post a.owner ∧ First accepts q n x s a ∧
      locate text a = some path ∧
      atPath text path = some (.call a.owner.record.source.text (spellings args)) ∧
      a.owner.record.inputs = values x args ∧
      (emitted q n x s)[(earlier accepts q n x s).length]? = some (point a) := by
  obtain ⟨q,parsed,h⟩ := refused.mp failed
  obtain ⟨post,evaluation⟩ := evaluate cfg entry (parse_iff.mp parsed).2
  obtain ⟨path,args,located,atCode,inputs⟩ := location failed
  exact ⟨q,post,path,args,parsed,evaluation.returns,present evaluation h.indexed,h,
    located,atCode,inputs,h.position⟩

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.First.indexed_step
#print axioms JsProof.JSCert.Source.CallOrder.First.position
#print axioms JsProof.JSCert.Source.CallOrder.refused
#print axioms JsProof.JSCert.Source.CallOrder.location
#print axioms JsProof.JSCert.Source.CallOrder.diagnosis
