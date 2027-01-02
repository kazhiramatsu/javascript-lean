import FlowArrayFromCellsTarget
import FlowLinearQuery

/-! Delete only a configurable own property, or succeed unchanged
when absent. After that step, dispatch primitive text and ordinary
values to the two entry points of the common copy machine. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCellsComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate)
open Flow (Runs)
open Objects (ObjectId Key Calls)
open Values (Datum)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells
open GeneratorMeta (V key)
variable {p : IteratorCells.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum} {ys : Elements}

open Flow.Linear.Query (eval)

def remove (k : Key) : Code Memory Unit :=
  .read fun h => fetch (h.node Id.source) fun o =>
    match o.own k with
    | none => .done ()
    | some d => insist d.configurable <| .write (h.setNode Id.source (o.erase k)) (.done ())

def setup (p : IteratorCells.Program) : Code Unit Memory :=
  match p with
  | .delete _ _ _ _ i =>
    (isolate (initial p) (remove (indexKey i))).bind fun result => .done result.2
  | _ => .done (initial p)

theorem setup_eq (p : IteratorCells.Program) : eval (setup p) = prepare p := by
  cases p with
  | delete a b n props i =>
    rw [setup,Flow.Linear.Query.bind,Flow.Linear.Query.run,remove,effect,Flow.Linear.lookup,
      prepare,Objects.Deletion.remove]
    cases (initial (.delete a b n props i)).node Id.source with
    | none => rfl
    | some obj =>
      dsimp only [Bind.bind,Option.bind]
      cases obj.own (indexKey i) with
      | none => rfl
      | some d => dsimp only; cases d.configurable <;> rfl
  | _ => rfl

def copy (p : IteratorCells.Program) (h : Memory) : Code Unit IteratorCells.End :=
  match p.chars with
  | some s => Flow.FromPlan.text (port invoke false) (ops invoke false) wrappers
      (.object Id.arrayCtor) Symbols.Constant.iterator.id 64 h s
  | none => Flow.FromPlan.attempt (port invoke p.objectCtor) p.contextOf (ops invoke p.objectCtor) 64 h

theorem copy_iff : Runs machine (copy p h) () out () ↔ p.copy h = some out := by
  rw [copy,Program.copy]
  cases p.chars with
  | some => exact Flow.FromPlan.text_iff (models invoke false)
  | none => exact Flow.FromPlan.attempt_iff (models invoke p.objectCtor)

theorem unique {other : IteratorCells.End} (first : Runs machine (copy p h) () out ())
    (second : Copied p h other) : out = other :=
  (copied (copy_iff.mp first)).unique second

end JsProof.Test262.IteratorCellsComposition
