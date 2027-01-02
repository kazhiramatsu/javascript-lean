import FlowTypedStaticMapDispatch

/-! Reading a report uses one shared object id for all callbacks.
Each read returns the original heap. The ordered observations include
both the values of the arguments and their actual count. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticMapComposition
open TypedStaticMap
open TypedStaticValues (State Memory mapId Supported)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays.Species (number)
open TypedArrayStates (target)
open Flow.Linear (Code machine effect sequence fetch require require_iff isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedArrayFactoryComposition (followed required)
variable {p : TypedStaticMap.Program} {s : Bool} {h t : Memory} {v self : V}
  {e : Element} {z : End State} {i : Nat} {args : List V}
open TypedSequencePlans (batch_iff)
open TypedStaticGate.Id (typed fromFn)
variable {rs : List Report} {r : Report}

abbrev Field := Nat × Objects.Key × V

def readFields (h : Memory) (fs : List Field) :=
  ∀ fn : Objects.Calls State,
    Trace (Flow.Events.compile (fun x : Field =>
      isolate h (TypedIntrinsic.read fn x.1 x.2.1 h.nodes.length)) fs)
      () (fs.map fun x => (.normal x.2.2,h)) ()

theorem fields_iff {fs : List Field} :
    readFields h fs ↔ ∀ x ∈ fs, Gets h x.1 x.2.1 x.2.2 := by
  constructor
  · intro all x mem fn
    have ran := batch_iff.mp (all fn) x mem
    exact TypedIntrinsic.trace_iff.mp (Flow.Linear.isolate_trace.mp ran).1
  · intro all fn
    exact batch_iff.mpr fun x mem => Flow.Linear.isolate_trace.mpr
      ⟨TypedIntrinsic.trace_iff.mpr (all x mem fn),rfl⟩

theorem field_cons {id : Nat} {k : Objects.Key} {fs : List Field} :
    readFields h ((id,k,v)::fs) ↔ Gets h id k v ∧ readFields h fs := by
  rw [fields_iff,fields_iff]
  constructor
  · exact fun all => ⟨all _ (.head _),fun x mem => all x (.tail _ mem)⟩
  · rintro ⟨first,rest⟩ x mem
    cases mem with
    | head => exact first
    | tail _ inside => exact rest x inside

theorem field_one {id : Nat} {k : Objects.Key} :
    readFields h [(id,k,v)] ↔ Gets h id k v := by
  rw [field_cons,fields_iff]
  exact ⟨And.left,fun all => ⟨all,fun _ no => nomatch no⟩⟩

def Row (h : Memory) (i : Nat) : Report → Prop
  | .receiver r => readFields h [(resultId,indexKey i,r.value)]
  | .parameters x k n =>
    ∃ obj, readFields h [(resultId,indexKey i,.object obj),
      (obj,key "kValue",.primitive x),(obj,key "k",number k),(obj,key "argsLength",number n)]

theorem row_iff : Row h i r ↔ Observed h i r := by
  cases r with
  | receiver => exact field_one
  | parameters =>
    unfold Row Observed
    refine exists_congr fun id => ?_
    rw [field_cons,field_cons,field_cons,field_one]

def Rows (h : Memory) : Nat → List Report → Prop
  | _,[] => True
  | i,r::rs => Row h i r ∧ Rows h (i+1) rs

theorem rows_iff : Rows h i rs ↔ Observations h i rs := by
  induction rs generalizing i with
  | nil => exact ⟨fun _ => .endOf,fun _ => trivial⟩
  | cons r rs ih =>
    rw [Rows,row_iff,ih]
    constructor
    · exact fun ⟨first,rest⟩ => .item first rest
    · intro all
      cases all with
      | item first rest => exact ⟨first,rest⟩

def Resolved (p : TypedStaticMap.Program) (s : Bool) :=
  let h := initial p
  TypedIntrinsic.Read (call p s) h typed (key "from") h.nodes.length (.normal (.object fromFn)) h

theorem resolved_iff : Resolved p s ↔ Lookup p s := TypedIntrinsic.trace_iff

end JsProof.Test262.TypedStaticMapComposition
