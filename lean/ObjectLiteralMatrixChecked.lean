import ObjectLiteralMatrixCells

/-! Evaluate the three expressions in one inner iteration. The expected
value comes from a complete regexp execution on the enumerated key. The
other two values are independently obtained with replaceAll. Calls use
the enumerated closure identity, receiver and ordered argument vector. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralMatrix
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCallback (Body Fits)
open LiteralCursor (heap)
open Enumerate (Fields Rows Visible namesOf item create created)
open LiteralCallback (methods job trace)
open Replacement (positions)
open LiteralCursor (performed)

structure Compared (id : ObjectId) (r : Row) (miss : Bool) (c : Query)
    (h t : Heap Unit) : Prop where
  closure : h.node id = some LiteralCursor.function
  pattern : c.source.compileG = some (LiteralReplace.code c.search)
  kept : Keeps h t
  results : ∃ a b expected,
    Replacement.Replaced .all c.subject c.search r.name a ∧
    Functional.Executed (methods id r.body) .all (job id c.subject c.search) h
      (trace h c.subject c.search b) ∧
    performed c.search h c.subject r.name (.normal (.primitive (.text expected)),t) ∧
    Text.Representable a ∧ Text.Representable b ∧ Text.Representable expected ∧
    a = expected ∧ b = expected ∧ (miss = true → expected = c.subject)

variable {id : ObjectId} {r : Row} {miss : Bool} {c : Query} {xs : List Object}

theorem compared (here : (world xs).node id = some LiteralCursor.function)
    (ready : Ready r) (safe : Checked miss c) :
    ∃ ys, Compared id r miss c (world xs) (world ys) := by
  obtain ⟨answer,ys,ids,agree,store,regex⟩ := LiteralCursor.reusable safe.input safe.search
    ready.body (by decide) (by decide) (by decide) 0 id xs ()
  refine ⟨ys,here,safe.compiled,fun node => store.frame node,answer,answer,answer,?_⟩
  rw [ready.paired]
  exact ⟨agree.plain,agree.callback,regex,agree.output,agree.output,agree.output,rfl,rfl,
    fun yes => agree.absent (safe.absent yes)⟩

inductive Iterated (id : ObjectId) (r : Row) (miss : Bool) :
    Heap Unit → List Query → Heap Unit → Prop where
  | nil : Iterated id r miss h [] h
  | next : Compared id r miss entry h u → Iterated id r miss u rest t →
      Iterated id r miss h (entry::rest) t

variable {h t : Heap Unit} {cases : List Query}

theorem Iterated.kept (done : Iterated id r miss h cases t) : Keeps h t := by
  induction done with
  | nil => exact Keeps.refl _
  | next step _ ih => exact Keeps.trans step.kept ih

theorem iterate (ready : Ready r) (ok : ∀ v ∈ cases, Checked miss v)
    (here : (world xs).node id = some LiteralCursor.function) :
    ∃ ys, Iterated id r miss (world xs) cases (world ys) := by
  induction cases generalizing xs with
  | nil => exact ⟨xs,.nil⟩
  | cons c rest ih =>
    obtain ⟨ys,step⟩ := compared here ready (ok c (List.mem_cons_self ..))
    obtain ⟨zs,more⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) (step.kept here)
    exact ⟨zs,.next step more⟩

end JsProof.Objects.LiteralMatrix
