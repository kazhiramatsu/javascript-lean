import ObjectJSONWriteLaws
import Test262JSONReviverRun

/-! A realm of freshly allocated data-only arrays and ordinary objects.
Neither built-in prototype supplies toJSON. Allocation tags, including
array brand, are taken from the initial image. The Get, own-key and
length observations instead refer to the live heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONWriteHeap
open Objects
open Values (Text Number)
open GeneratorMeta (V Store)
open Reviver (Action)

variable {S : Type}

def read (s : Heap S) (v : V) (key : Text) : Action S V :=
  match v with
  | .object i => get JSONReviver.noGetters s i (.string key) v s.nodes.length
  | .primitive (.big _) =>
    if key = JSONWrite.field then some (.normal .undef,s) else none
  | _ => none

def world (source : Store) : JSONWrite.Ops S where
  getV := read
  callable _ := false
  call _ _ _ _ := none
  unbox s i := some (.normal (.value (.object i)),s)
  isArray := JSONReviver.arrayTag source
  length := JSONReviver.arrayLength
  keys := JSONReviver.objectKeys
  number := NumberText.render

theorem gets {source : Store} {s : Heap S} {i key out} :
    (world source).getV s (.object i) key = some out ↔
      Get JSONReviver.noGetters s i (.string key) (.object i) s.nodes.length out :=
  get_iff.symm

theorem keys {source : Store} {s : Heap S} {i o} (node : s.node i = some o) :
    (world source).keys s i = some (.normal (JSONReviver.collect o o.ownKeys),s) ∧
      (JSONReviver.collect o o.ownKeys).map (fun k => Objects.Value.primitive (.text k)) =
        o.ownKeys.filterMap (Enumerate.visible o) := by
  refine ⟨?_,JSONReviver.collected _ _⟩
  change JSONReviver.objectKeys s i = _
  rw [JSONReviver.objectKeys,node]
  rfl

theorem number {n : Number} {s} (ok : (world (S := S) source).number n = some s) :
    NumberText.spelling n = s ∧ NumericText.toNumber s = some (NumberText.canonical n) :=
  NumberText.render_iff.mp ok

theorem bigint {source : Store} {s : Heap S} {n : Int} :
    JSONWrite.start (world source) 1 {} 0 s (.primitive (.big n)) = some (.typeError,(s.allocate
      (Reviver.root 0 (.primitive (.big n)))).2) := by
  let obj := Reviver.root 0 (.primitive (.big n))
  let i := (s.allocate obj).1
  let h := (s.allocate obj).2
  have got : read h (.object i) [] = some (.normal (.primitive (.big n)),h) := by
    have own : h.node i = some obj := Heap.node_allocate s obj
    have positive : h.nodes.length = s.nodes.length+1 := by
      change (s.nodes ++ [obj]).length = _
      rw [List.length_append]
      rfl
    rw [read,Objects.get,positive,Objects.search,own]
    rfl
  change JSONWrite.run (world source) 1 {settings := {}} h i [] = _
  rw [JSONWrite.run,JSONWrite.prepare]
  change Reviver.thenDo (Reviver.thenDo (read h (.object i) []) _) _ = _
  rw [got]
  rfl

end JsProof.Test262.JSONWriteHeap
