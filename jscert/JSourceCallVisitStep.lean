import JSourceCallTreeExamples
import FlowVisitSequence

/-!
Decompose a reachable request at a bind, a send, or a parameter frame.
All transitions use the actual result and world of the preceding plan.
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

open Flow (Plan Action Visits Request)

variable {A B : Type} {a : A} {u : Flow.World}
  {body : Plan Flow.World Request Flow.Reply A}
  {k : A → Plan Flow.World Request Flow.Reply B}

theorem at_bind (ran : Flow.Runs (Flow.system m) body s a u) :
    Visits (Flow.expand m) (body.bind k) s op t ↔
      Visits (Flow.expand m) body s op t ∨ Visits (Flow.expand m) (k a) u op t := by
  rw [Flow.Visits.bind_iff]
  constructor
  · rintro (before|⟨b,w,first,next⟩)
    · exact .inl before
    · obtain ⟨rfl,rfl⟩ := first.deterministic ran
      exact .inr next
  · exact fun hit => hit.imp_right (fun next => ⟨_,_,ran,next⟩)

theorem at_action {p : Action A} {next : A → Action B}
    (ran : Flow.Runs (Flow.system m) p s (.ok a) u) :
    Visits (Flow.expand m) (Flow.Act.bind p next) s op t ↔
      Visits (Flow.expand m) p s op t ∨ Visits (Flow.expand m) (next a) u op t := by
  rw [Flow.Act.bind,at_bind ran]

theorem at_request {request : Request} {next : Flow.Reply → Plan Flow.World Request Flow.Reply A}
    (closed : ∀ r w, ¬ Visits (Flow.expand m) (next r) w op t) :
    Visits (Flow.expand m) (.request request next) s op t ↔
      op = request ∧ t = s ∨ Visits (Flow.expand m) (Flow.expand m request) s op t := by
  constructor
  · intro seen
    cases seen with
    | here => exact .inl ⟨rfl,rfl⟩
    | inside sub => exact .inr sub
    | after _ sub => exact False.elim (closed _ _ sub)
  · rintro (⟨rfl,rfl⟩|hit)
    · exact .here
    · exact .inside hit

theorem at_send {request : Request} :
    Visits (Flow.expand m) (.send request) s op t ↔
      op = request ∧ t = s ∨ Visits (Flow.expand m) (Flow.expand m request) s op t :=
  at_request (fun _ _ h => by cases h)

theorem at_frame {frame : Flow.Frame} {p : Action A} :
    Visits (Flow.expand m) (Flow.Act.enter frame subject p) s op t ↔
      Visits (Flow.expand m) p ⟨s.heap,[frame],subject⟩ op t := by
  constructor
  · intro visit
    cases visit with
    | read v =>
      cases v with
      | write inner =>
        rcases Flow.Visits.bind_iff.mp inner with hit|⟨_,_,_,late⟩
        · exact hit
        · cases late with
          | read last =>
            cases last with
            | write done => cases done
  · exact fun h => .read (.write (Flow.Visits.bind_left h))

theorem no_done {a : A} : ¬ Visits (Flow.expand m) (.done a) s op t :=
  fun h => by cases h

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.at_bind
#print axioms JsProof.JSCert.Source.CallVisit.at_action
#print axioms JsProof.JSCert.Source.CallVisit.at_request
#print axioms JsProof.JSCert.Source.CallVisit.at_send
#print axioms JsProof.JSCert.Source.CallVisit.at_frame
#print axioms JsProof.JSCert.Source.CallVisit.no_done
