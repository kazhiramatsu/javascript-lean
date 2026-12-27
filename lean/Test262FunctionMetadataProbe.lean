import Test262FunctionMetadataResolve

/-!
The pinned verifyProperty form requests all three flags. A read-only
function name or length survives the assignment probe. An enumerable
writable method is restored after a successful assignment. The final
delete of a configurable property persists in either case.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

open Classes (Memory)
open Classes.WithProperties (trip trip_probe trial)

def Expected.observed : Expected → JSVal
  | .text s => textValue s
  | .number n => FunctionMetadata.number n

def Expected.replacement : Expected → JSVal
  | .text s => textValue (if s == ascii "unlikelyValue" then ascii "unlikelyValue2"
                         else ascii "unlikelyValue")
  | .number 0 => FunctionMetadata.number 1
  | .number (n+1) => FunctionMetadata.number n

def Expected.label : Expected → Text
  | .text _ => ascii "name"
  | .number _ => ascii "length"

def inspect (h : Store) (id : ObjectId) (q : Request) : Option (JSVal × Store) := do
  let o ← h.node id
  let k := Key.string q.label
  match q.value with
  | some expected =>
    if q.label = expected.label ∧ q.writable = false ∧ q.enumerable = false ∧
       q.configurable = true ∧
       o.own k = some (.data expected.observed false false true) ∧
       expected.observed ≠ expected.replacement then
      return (expected.observed,h.setNode id (o.erase k))
    none
  | none =>
    let .data (.object fn) true true true ← o.own k | none
    if q.writable = true ∧ q.enumerable = true ∧ q.configurable = true then
      let test ← trial (.object fn)
      return (.object fn,trip h id o k (.object fn) test true)
    none

theorem readonly_probe {h : Store} {id key o old test}
    (node : h.node id = some o) (own : o.own key = some (.data old false false true))
    (different : old ≠ test) (call : Calls Memory) :
    Properties.Probed call h id key old test false (h.setNode id (o.erase key)) := by
  have seen : Get call h id key (.object id) 1 (.normal old,h) :=
    ⟨_,.own node own,.data⟩
  have no : Properties.same old test = false :=
    Bool.eq_false_iff.mpr (fun hit => different ((Properties.same_iff _ _).mp hit))
  have write : Properties.WriteProbe call h id key old test false h :=
    ⟨h,old,⟨_,.own node own,.readonly⟩,seen,no,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨removed,final,gone⟩ := Properties.delete_present node own rfl
  exact ⟨o,h,o,_,node,own,seen,Properties.hidden node own,write,node,own,removed,final,gone⟩

inductive Inspected (h : Store) (i : ObjectId) (q : Request) : JSVal → Store → Prop where
  | metadata {expected : Expected} :
      q.value = some expected → q.label = expected.label →
      q.writable = false → q.enumerable = false → q.configurable = true →
      (∀ call, Properties.Probed call h i (.string q.label) expected.observed
        expected.replacement false after) →
      Inspected h i q expected.observed after
  | method {fn : ObjectId} :
      q.value = none → q.writable = true → q.enumerable = true → q.configurable = true →
      trial (.object fn) = some test →
      (∀ call, Classes.WithProperties.Probe call h i (.string q.label)
        (.object fn) test true after) →
      Inspected h i q (.object fn) after

theorem inspected {h i q v after} (ok : inspect h i q = some (v,after)) :
    Inspected h i q v after := by
  rw [inspect] at ok
  obtain ⟨o,node,ok⟩ := splitBind ok
  cases value : q.value with
  | some expected =>
    rw [value] at ok
    change (if q.label = expected.label ∧ q.writable = false ∧ q.enumerable = false ∧
       q.configurable = true ∧
       o.own (.string q.label) = some (.data expected.observed false false true) ∧
       expected.observed ≠ expected.replacement then
       some (expected.observed,h.setNode i (o.erase (.string q.label)))
       else none) = some (v,after) at ok
    split at ok
    · rename_i required
      obtain ⟨label,w,e,c,own,distinct⟩ := required
      cases ok
      exact .metadata value label w e c (readonly_probe node own distinct)
    · cases ok
  | none =>
    rw [value] at ok
    obtain ⟨d,own,ok⟩ := splitBind ok
    cases d with
    | accessor => cases ok
    | data old w e c =>
      cases old with
      | primitive | symbol => cases ok
      | object fn =>
        cases w <;> cases e <;> cases c <;> try cases ok
        change (if q.writable = true ∧ q.enumerable = true ∧ q.configurable = true then do
          let test ← trial (.object fn)
          return (.object fn,trip h i o (.string q.label) (.object fn) test true)
          else none) = some (v,after) at ok
        split at ok
        · rename_i required
          obtain ⟨w,e,c⟩ := required
          obtain ⟨test,chosen,ok⟩ := splitBind ok
          cases ok
          exact .method value w e c chosen (fun call => trip_probe call node own test)
        · cases ok

theorem Inspected.deleted {h i q v after} (ok : Inspected h i q v after) :
    ∃ o, after.node i = some o ∧ o.own (.string q.label) = none := by
  cases ok with
  | metadata _ _ _ _ _ proved =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,node,missing⟩ :=
      proved (fun _ _ _ heap => (.typeError,heap))
    exact ⟨_,node,missing⟩
  | method _ _ _ _ _ proved =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,node,missing⟩ :=
      proved (fun _ _ _ heap => (.typeError,heap))
    exact ⟨_,node,missing⟩
end JsProof.Test262.FunctionMetadata
