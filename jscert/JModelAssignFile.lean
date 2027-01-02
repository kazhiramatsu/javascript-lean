import JModelAssignSeries
import JModelAssignCommand

/-! The two comparison modes share one proof. Every invocation splits
the same program trace and its observer resumes on the resulting heap.
The source certificate includes at least one such invocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AssignVM
open Objects (Heap ObjectId Key Descriptor)
open Test262.Assignments (Locals Realm V)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence fetch insist)
open Flow.Linear.Commands (receipt exact_run)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
variable {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.Assignments (Statement Assignment Use methods initial)
open TransferVM (Walk)
variable {cmp : Bool} {xs ys items : List Statement} {a : Assignment} {use : Use}

abbrev Trace (cmp : Bool) := Walk (command cmp)

theorem trace_iff : Trace cmp h items t ↔ Test262.Assignments.Sequence cmp h items t :=
  (Flow.Linear.Commands.series_trace (walk:=Test262.Assignments.execute cmp) (command_effect cmp)
    (fun _ => rfl) (fun _ _ _ => rfl) items).trans (Test262.Assignments.execute_iff cmp h items t)

def Visit (cmp : Bool) (h : Realm) (xs : List Statement) (a : Assignment) (use : Use)
    (ys : List Statement) (t : Realm) :=
  ∃ before target sources ready out after,
    Trace cmp h xs before ∧ Runs machine (prepare a) before (target,sources) ready ∧
    TransferVM.History ordinary methods ready target sources out ∧ use.consume out = some after ∧
    Trace cmp after ys t

theorem at_call :
    Trace cmp h (xs ++ .invoke a use :: ys) t ↔ Visit cmp h xs a use ys t := by
  rw [Trace,TransferVM.splice]
  constructor
  · rintro ⟨before,after,first,run,last⟩
    obtain ⟨target,sources,ready,out,prep,seen,used⟩ := invoked_iff.mp run
    exact ⟨_,_,_,_,_,_,first,prep,seen,used,last⟩
  · rintro ⟨before,target,sources,ready,out,after,first,prep,seen,used,last⟩
    exact ⟨_,_,first,invoked_iff.mpr ⟨_,_,_,_,prep,seen,used⟩,last⟩

theorem at_catch {type} (tr : Trace cmp h (xs ++ .invoke a (.throws type) :: ys) t) :
    ∃ before target sources ready out,
      Trace cmp h xs before ∧ Runs machine (prepare a) before (target,sources) ready ∧
      TransferVM.History ordinary methods ready target sources out ∧ Trace cmp out.heap ys t ∧
      ((type = true ∧ out.result = .typeError) ∨
       (type = false ∧ ∃ id, out.result = .throwValue (.object id) ∧
        out.heap.extra.errors.contains id = true)) := by
  obtain ⟨before,target,sources,ready,out,after,first,prep,seen,used,last⟩ := at_call.mp tr
  obtain ⟨rfl,threw⟩ := Use.caught used
  exact ⟨_,_,_,_,_,first,prep,seen,last,threw⟩

theorem at_same {ob want} (tr : Trace cmp h (xs ++ .same ob want :: ys) t) :
    ∃ u v, Trace cmp h xs u ∧ Test262.Assignments.Observation.eval u ob = some v ∧
      Test262.Assignments.expected u want = some v ∧ Trace cmp u ys t := by
  obtain ⟨u,b,past,run,last⟩ := TransferVM.splice.mp tr
  obtain ⟨rfl,_,actual,wanted⟩ := Test262.Assignments.Performs.observed
    ((Test262.Assignments.step_iff _ _ _ _).mp ((exact_run (command_effect _ _ _)).mp run))
  exact ⟨_,_,past,actual,wanted,last⟩

def Checked (cmp : Bool) (ss : List Statement) :=
  ss ≠ [] ∧ Test262.Assignments.Selected cmp ss ∧
    ∃ t xs a use ys, ss = xs ++ .invoke a use :: ys ∧ Visit cmp initial xs a use ys t

theorem checked : Checked cmp items ↔ items ≠ [] ∧ Test262.Assignments.Completes cmp items := by
  constructor
  · rintro ⟨ne,sel,t,xs,a,use,ys,rfl,visit⟩
    exact ⟨ne,sel,_,trace_iff.mp (at_call.mpr visit)⟩
  · rintro ⟨ne,sel,t,run⟩
    obtain ⟨xs,s,ys,rfl,hit⟩ := TransferVM.position sel.1
    cases s <;> try cases hit
    exact ⟨ne,sel,_,_,_,_,_,rfl,at_call.mp (trace_iff.mpr run)⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W} {src : String} {strict : Bool} :
    Test262.Assignments.Pass cmp strict src ↔ Accepted sys first Test262.Assignments.lexAll
      Test262.Assignments.parse strict src (Checked cmp) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,ss,lex,parse,completed⟩ => ⟨ts,ss,lex,parse,checked.mpr completed⟩,
    fun ⟨ts,ss,lex,parse,completed⟩ => ⟨ts,ss,lex,parse,checked.mp completed⟩⟩

end JsProof.JSCert.Registered.AssignVM
