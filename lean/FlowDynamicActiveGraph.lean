import FlowDynamicActiveDelivery
import FlowDynamicActiveScript
import FlowModuleExec

/-!
Keep the script's promise, complete request batch and instruction trace
together. Separately verify the linked leaf's operation trace and the
absence of a then export before resolving to the namespace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicActiveComposition
open DynamicActive (Argument Batch Request Tasks)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

open DynamicActive (Enters Comparison schedule names noThen loaded)
open Modules (File)

structure Entered (strict : Bool) (source : String) (p : DynamicActive.Program) : Prop where
  sourceText : DynamicActive.Read.Reads strict source p
  control : Enters strict p.form
  grammar : ∀ t ∈ p.expr.tails, Negative.Imports.Permitted strict t.site
  execution : Trace strict (ordinary p strict) (p.snapshot strict)
  enteredOnce : (p.snapshot strict).declarations.entered = [.evaluation p.expr]
  assertions : ∀ c ∈ (p.snapshot strict).comparisons, c.actual = c.expected
  result : (p.snapshot strict).result = p.form.completion (schedule p.expr {}).1
  issued : (p.snapshot strict).batch.requests.map Request.name = names p.expr
  count : (p.snapshot strict).batch.tasks.fresh = p.expr.depth

variable {strict : Bool} {src : String} {p : DynamicActive.Program}

theorem entered_iff : Entered strict src p ↔ DynamicActive.Entered strict src p :=
  ⟨fun h => ⟨h.sourceText,h.control,h.grammar,ordinary_iff.mp h.execution,h.enteredOnce,
    h.assertions,h.result,h.issued,h.count⟩,
   fun h => ⟨h.sourceText,h.control,h.grammar,ordinary_iff.mpr h.execution,h.enteredOnce,
    h.assertions,h.result,h.issued,h.count⟩⟩

theorem Entered.requested (h : Entered strict src p) :
    (p.snapshot strict).declarations.entered ≠ [] ∧
    (p.snapshot strict).batch.requests ≠ [] ∧
    0 < (p.snapshot strict).batch.tasks.fresh := by
  rw [h.enteredOnce,h.count]
  refine ⟨List.cons_ne_nil _ _,?_,p.expr.positive⟩
  intro eq
  have names := h.issued
  rw [eq,List.map_nil,DynamicActive.names_eq] at names
  cases names

structure Available (source dep : File) : Prop where
  valid : (DynamicActive.host source dep).valid dep.name = true
  empty : Runtime.Lex.Scanned false true (bytes dep.source) []
  evaluation : ∃ db code, Modules.table [dep] = some db ∧
    Modules.Links db dep.name .ready ∧
    Modules.leaf db {name := dep.name} true = some code ∧
    ModuleExecComposition.Trace (fun _ => none) code (loaded dep) ∧
    Modules.Resolves db (noThen dep) .absent

theorem available_iff {source dep : File} :
    Available source dep ↔ DynamicActive.Available source dep := by
  constructor
  · intro h
    obtain ⟨db,code,table,links,leaf,run,absent⟩ := h.evaluation
    exact ⟨h.valid,h.empty,db,code,table,links,leaf,ModuleExecComposition.trace_iff.mp run,absent⟩
  · intro h
    obtain ⟨db,code,table,links,leaf,run,absent⟩ := h.evaluation
    exact ⟨h.valid,h.empty,db,code,table,links,leaf,ModuleExecComposition.trace_iff.mpr run,absent⟩

end JsProof.Test262.DynamicActiveComposition
