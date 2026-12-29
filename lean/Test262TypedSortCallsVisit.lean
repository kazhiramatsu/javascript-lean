import Test262TypedSortCallsHistory
import Test262TypedSortPlan

/-!
Tie each candidate comparison list to a validated typed array. A
throwing comparator returns the original byte history unchanged,
immediately after the first invocation. A logging callback returns
undefined, coerces to NaN, and compares equal, so the stable result
retains all input occurrences.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)
open TypedColumn (Built witness ready)
open TypedSort (Filled Opens Reordered snap)
open TypedArrayStates (targetId)
open DataViews (History Admits)

def tie (_ : V) : Option ArraySort.SortKey := some (.numeric 0)

def front (p : Program) (e : Element) :=
  ready true p.input e && decide (TypedColumn.normalize e p.input = some p.input)

def sortable (p : Program) :=
  match p.mode with
  | .stop .. => true
  | .save .. => decide (TypedArrays.Order.order tie p.input = some p.input)

inductive Finished (w : TypedArrays.Witness) (le : Bool) (xs : Column)
    (initial : History) : Mode → History → Bool → Prop where
  | error : (∀ pick, Admits pick initial → TypedChange.Gathered (snap w le initial pick) 0 xs) →
      Finished w le xs initial (.stop count) initial true
  | normal : returnKey = some (.ofNat 0) → Reordered w le tie xs xs initial last →
      Finished w le xs initial (.save x y) last false

def caught : Mode → Bool
  | .stop _ => true
  | .save .. => false

def Run (p : Program) (e : Element) (f : Factory) (le strict : Bool) :=
  let req := ((TypedColumn.input true p.input).sample e).request
  let w := witness true p.input e f
  Opens .zero (req.layout e f) (req.capacity e) ∧ w.id = targetId ∧
  ∃ s, Built true p.input p.input e f le s ∧ Filled w le s p.input ∧
    ∀ qs, Admitted p qs → Checked p.mode strict qs ∧
      ∃ t, Finished w le p.input s p.mode t (caught p.mode)

theorem run {p : Program} {e : Element} {f : Factory} {flags : Features}
    (limit : p.input.length ≤ 10) (start : front p e = true)
    (stop : p.mode.verify p.input = true) (normal : sortable p = true)
    (off : flags.immutable = false) (selected : f ∈ TypedCtorNew.options true flags)
    (le strict : Bool) : Run p e f le strict := by
  obtain ⟨init,exactCells⟩ := Bool.and_eq_true_iff.mp start
  have decoded := of_decide_eq_true exactCells
  obtain ⟨s,built⟩ := TypedColumn.built (flags:=flags) init decoded (fun _ => off) selected le
  have filled := TypedSort.filled (TypedSort.named limit) built.size
    (fun _ h => by cases h) built.writes
  have fit := TypedArraySetup.in_bounds (Bool.and_eq_true_iff.mp init).1 f
  refine ⟨TypedSort.opens .zero fit,rfl,s,built,filled,?_⟩
  intro qs valid
  refine ⟨checks valid.1 stop valid.2 _,?_⟩
  cases mode : p.mode with
  | stop count => exact ⟨s,.error (fun pick ok => TypedChange.reads (filled.image pick ok))⟩
  | save x y =>
    rw [sortable,mode] at normal
    have sorted := TypedArrays.Order.order_iff.mp (of_decide_eq_true normal)
    obtain ⟨last,done⟩ := TypedSort.reorder filled sorted built.normalized
    exact ⟨last,.normal callback_ties.2 done⟩
end JsProof.Test262.TypedSortCalls
