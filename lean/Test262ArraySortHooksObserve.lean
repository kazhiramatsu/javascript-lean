import Test262ArraySortHooksWrite
import Test262ArrayHolderObserve

/-!
Ordinary in walks the full chain. hasOwnProperty instead dispatches
the inherited method with the original array as receiver. Assertion
reads must be data properties or absent. This ensures assertions cannot
cause another log write.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortHooks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)

def target (isLog : Bool) := if isLog then control else source
def property : Option Nat → Key
  | none => lengthKey
  | some i => indexKey i

def Observation.check (h : Memory) : Observation → Bool
  | .field log idx d => checkedField h (target log) (property idx) (.primitive d)
  | .member false name b =>
    match search h source (.string name) h.nodes.length with
    | none => false
    | some hit => decide (hit.isSome = b)
  | .member true name b =>
    checkedField h source (key "hasOwnProperty") (.object ownId) &&
    match h.node source with
    | none => false
    | some o => decide (OwnCheck.Probe.answer .hasOwnProperty (o.own (.string name)) = b)

def Observation.Holds (h : Memory) : Observation → Prop
  | .field log idx d => Reads h (target log) (property idx) (.primitive d)
  | .member false name b =>
      ∃ hit, Search h source (.string name) h.nodes.length hit ∧ hit.isSome = b
  | .member true name b =>
      Reads h source (key "hasOwnProperty") (.object ownId) ∧
      OwnCheck.Probe.Checked ArrayHolder.conversion Symbols.Constant.toPrimitive.id
        (fun _ _ => true) .hasOwnProperty (.object source) (.primitive (.text name))
        h (.normal (flag b),h)

theorem observation {h : Memory} {q : Observation} (ok : q.check h = true) : q.Holds h := by
  cases q with
  | field log idx d => exact checked_get ok
  | member own name b =>
    cases own with
    | false =>
      rw [Observation.check] at ok
      cases path : search h source (.string name) h.nodes.length with
      | none => rw [path] at ok; cases ok
      | some hit =>
        rw [path] at ok
        exact ⟨hit,search_iff.mpr path,of_decide_eq_true ok⟩
    | true =>
      obtain ⟨method,val⟩ := Bool.and_eq_true_iff.mp ok
      cases found : h.node source with
      | none => rw [found] at val; cases val
      | some o =>
        rw [found] at val
        have eq : OwnCheck.Probe.answer .hasOwnProperty (o.own (.string name)) = b :=
          of_decide_eq_true val
        subst b
        refine ⟨checked_get method,?_⟩
        apply OwnCheck.Probe.object_result (k:=.string name) rfl _ found
        exact OwnCheck.Probe.toKey_iff.mp rfl

theorem all_checks {h : Memory} {qs : List Observation}
    (ok : qs.all (Observation.check h) = true) :
    ∀ q ∈ qs, q.Holds h := by
  induction qs with
  | nil => intro q h; cases h
  | cons a tail ih =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    intro q elem
    rcases List.mem_cons.mp elem with rfl | hit
    · exact observation x
    · exact ih y q hit
end JsProof.Test262.ArraySortHooks
