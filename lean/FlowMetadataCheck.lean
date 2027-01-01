import FlowMetadataProbe

/-!
Only a matching own descriptor admits a probe. In particular a method
must be an object-valued data property. Neither an inherited value nor
a getter returning a function is sufficient.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionMetadataComposition
open Values Objects FunctionMetadata
open Classes (Memory)
open Classes.WithProperties (trip trial trip_probe)

def choose (h : Store) (i : ObjectId) (q : Request) : Option (JSVal × Bool) := do
  let o ← h.node i
  let k := Key.string q.label
  match q.value with
  | some expected =>
    if q.label = expected.label ∧ q.writable = false ∧ q.enumerable = false ∧
       q.configurable = true ∧
       o.own k = some (.data expected.observed false false true) ∧
       expected.observed ≠ expected.replacement then
      return (expected.replacement,false)
    none
  | none =>
    let .data (.object fn) true true true ← o.own k | none
    if q.writable = true ∧ q.enumerable = true ∧ q.configurable = true then
      return (← trial (.object fn),true)
    none

def check (call : Calls Memory) (i : ObjectId) (q : Request) : ProbeCode JSVal :=
  .read fun h => match choose h i q with
    | some (test,w) => probe call i (.string q.label) test w
    | none => .blocked "expected an own function property"

variable {call : Calls Memory} {i : ObjectId} {q : Request} {h t : Store} {v : JSVal}

theorem choose_probe {test w} (found : choose h i q = some (test,w)) :
    Flow.Runs isolated (probe call i (.string q.label) test w) h v t ↔
      inspect h i q = some (v,t) := by
  rw [choose] at found
  obtain ⟨o,node,found⟩ := splitBind found
  rw [inspect,node,Option.bind_eq_bind,Option.bind_some]
  dsimp only
  cases value : q.value with
  | some expected =>
    rw [value] at found
    dsimp only at found ⊢
    split
    · rename_i valid
      rw [ite_eq_left valid] at found
      cases found
      obtain ⟨_,_,_,_,own,distinct⟩ := valid
      obtain ⟨_,_,_,_,_,_,get,_,write,_,_,del,_⟩ := readonly_probe node own distinct call
      exact probe_iff get write del
    · rename_i invalid
      rw [ite_eq_right invalid] at found
      cases found
  | none =>
    rw [value] at found
    obtain ⟨d,own,found⟩ := splitBind found
    rw [own,Option.bind_eq_bind,Option.bind_some]
    cases d with
    | accessor => cases found
    | data old a b c =>
      cases old with
      | primitive | symbol => cases found
      | object fn =>
        cases a <;> cases b <;> cases c <;> try cases found
        dsimp only at found ⊢
        split
        · rename_i valid
          rw [ite_eq_left valid] at found
          obtain ⟨u,chosen,found⟩ := splitBind found
          cases found
          rw [chosen,Option.bind_eq_bind,Option.bind_some]
          obtain ⟨_,_,_,_,_,_,get,_,write,_,_,del,_⟩ := trip_probe call node own test
          exact probe_iff get write del
        · rename_i invalid
          rw [ite_eq_right invalid] at found
          cases found

theorem check_iff :
    Flow.Runs isolated (check call i q) h v t ↔ Inspected h i q v t := by
  rw [check,Flow.Runs.read_iff,← inspect_iff]
  cases picked : choose h i q with
  | some pair =>
    obtain ⟨_,_⟩ := pair
    exact choose_probe picked
  | none =>
    constructor
    · intro ran; cases ran
    · intro ok
      cases inspected ok with
      | metadata value label w e c proved =>
        have p := proved call
        have ne := readonly_distinct p
        obtain ⟨o,_,_,_,node,own,_⟩ := p
        rw [choose,node,Option.bind_eq_bind,Option.bind_some] at picked
        dsimp only at picked
        rw [value] at picked
        dsimp only at picked
        rw [ite_eq_left ⟨label,w,e,c,own,ne⟩] at picked
        cases picked
      | method value w e c chosen proved =>
        obtain ⟨o,_,_,_,node,own,_⟩ := proved call
        rw [choose,node,Option.bind_eq_bind,Option.bind_some] at picked
        dsimp only at picked
        rw [value] at picked
        dsimp only at picked
        rw [own,Option.bind_eq_bind,Option.bind_some] at picked
        dsimp only at picked
        rw [ite_eq_left ⟨w,e,c⟩,chosen] at picked
        cases picked

end JsProof.Test262.FunctionMetadataComposition
