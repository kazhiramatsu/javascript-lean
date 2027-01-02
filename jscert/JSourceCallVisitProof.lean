import JSourceCallVisitCalls

/-!
Tie each linked request to the original export, its contract, a
single invocation of the original Flow function, and a live JSCert
closure with the actual arguments retained in the final heap.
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

open Flow (Visits)
variable {event a b : Event} {record : Site}

structure Linked (q : Code) (n : Nat) (x : Flow.Val) (post : St) (event : Event) : Prop where
  numbered : event ∈ events n 0 x q
  row : Pipe.Row (moduleFor q) (Pipe.contracts 0 (terms q)) event.number event.record.source
  stored : CallTree.Record post.val event.record

theorem present (h : Evaluated cfg st cx n q x after) (mem : event ∈ events n 0 x q) :
    Linked q n x after event := by
  refine ⟨mem,(labelled x).1 q n _ (Pipe.linked _) event mem,h.records _ ?_⟩
  rw [← (projected x).1 q n 0]
  exact List.mem_map_of_mem mem

theorem Linked.at_site (h : Linked q n x after event) : event.record ∈ sites n x q :=
  (from_site q n 0 x event.record).mp ⟨event,h.numbered,rfl⟩

theorem Linked.spelling (h : Linked q n x after event) :
    Flow.ModuleResult event.record.source.text (Param.program event.record.source.cmds)
      [Param.contract (Param.form event.record.source.cmds)] ∧
    Nested.spelling (getObj after.val (WithStmt.pointer event.record.fn).val) =
      (Binding.origin event.record.source.text).val :=
  ⟨event.record.source.moduleResult,h.stored.spelling⟩

theorem Linked.call (h : Linked q n x after event) (s : Flow.World) :
    Flow.CorrectCall (moduleFor q) (Pipe.contracts 0 (terms q)) (event.number+1) s
      .undef event.record.inputs (Pipe.contract event.number event.record.source) ∧
    Flow.Runs (Flow.system (Param.program event.record.source.cmds))
      (Flow.call (Param.program event.record.source.cmds) "run" event.record.inputs .undef)
      s (.ok event.record.output) s :=
  ⟨h.row.correct _ _ _,(h.row.original _ _ _ _ _).mp (h.row.run _ _ _)⟩

theorem Linked.reached (h : Linked q n x after event) (s : Flow.World) :
    Visits (Flow.expand (moduleFor q)) (program q x) s event.request s :=
  Event.visited h.numbered s

theorem Linked.arguments (h : Linked q n x after event) :
    let addr := ArgObject.addr (event.record.activation+1)
    Property.readOwn after.val addr (.string StringBox.name) =
      some (ArgObject.size event.record.inputs.length) ∧
      ∀ j v, event.record.inputs[j]? = some v →
        Property.readOwn after.val addr (.string (ByteIndex.digits j)) = some (.fresh v) :=
  ⟨h.stored.length,fun _ _ hit => h.stored.argument hit⟩

theorem Linked.number (l : Linked q n x after a) (r : Linked q n x after b) :
    a.number = b.number ↔ a.record.activation = b.record.activation :=
  ⟨fun eq => congrArg (fun e : Event => e.record.activation)
      (by_number l.numbered r.numbered eq),
    fun eq => congrArg Event.number (by_activation l.numbered r.numbered eq)⟩

theorem record_iff (h : Evaluated cfg st cx n q x after) :
    record ∈ sites n x q ↔ ∃ event, Linked q n x after event ∧ event.record = record := by
  constructor
  · intro mem
    obtain ⟨event,live,eq⟩ := (from_site q n 0 x record).mpr mem
    exact ⟨event,present h live,eq⟩
  · rintro ⟨event,link,rfl⟩
    exact link.at_site

theorem visits_iff (h : Evaluated cfg st cx n q x after) :
    Visits (Flow.expand (moduleFor q)) (program q x) s op t ↔
      ∃ event, Linked q n x after event ∧ event.hit s op t := by
  rw [all_requests q x n]
  exact ⟨fun ⟨e,mem,seen⟩ => ⟨e,present h mem,seen⟩,
    fun ⟨e,link,seen⟩ => ⟨e,link.numbered,seen⟩⟩

theorem calls_iff (h : Evaluated cfg st cx n q x after) :
    Visits (Flow.expand (moduleFor q)) (program q x) s (.invoke id subject vs) t ↔
      ∃ event, Linked q n x after event ∧ id = event.number+1 ∧
        subject = .undef ∧ vs = event.record.inputs ∧ t = s := by
  rw [invocation n]
  exact ⟨fun ⟨e,mem,info⟩ => ⟨e,present h mem,info⟩,
    fun ⟨e,link,info⟩ => ⟨e,link.numbered,info⟩⟩

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.present
#print axioms JsProof.JSCert.Source.CallVisit.Linked.at_site
#print axioms JsProof.JSCert.Source.CallVisit.Linked.spelling
#print axioms JsProof.JSCert.Source.CallVisit.Linked.call
#print axioms JsProof.JSCert.Source.CallVisit.Linked.reached
#print axioms JsProof.JSCert.Source.CallVisit.Linked.arguments
#print axioms JsProof.JSCert.Source.CallVisit.Linked.number
#print axioms JsProof.JSCert.Source.CallVisit.record_iff
#print axioms JsProof.JSCert.Source.CallVisit.visits_iff
#print axioms JsProof.JSCert.Source.CallVisit.calls_iff
