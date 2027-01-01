import Test262TemporalInfinity
import FlowTemporalFieldsRead
import FlowTemporalInvalidCompare

/-!
Read earlier fields and convert them in order. The first occurrence of
the requested numeric key returns the actual field value. No suffix
is consulted, even if a subsequent conversion would itself fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open TemporalInvalidComposition (test_step)
variable {xs : Bag} {order rest : List Part}

def fetchField (b : ObjectId) (xs : Bag) (k : Part) : List Part → Code S V
  | [] => .blocked "numeric field not found"
  | j::js =>
    if j = k then
      (TemporalWorld.lookup 2 b k.key).bind fun v =>
        seq (ensure (TemporalTypes.numberKey k)) (.done v)
    else
      (TemporalFields.field b j (TemporalTypes.lookup j xs)).bind fun
        | .proceed => fetchField b xs k js
        | .range => .blocked "a previous field failed"

theorem fetch_iff : Runs sys (fetchField b xs k order) w v t ↔ Fetch w b xs k v order ∧ w = t := by
  induction order with
  | nil => exact ⟨(fun h => by cases h),fun h => by cases h.1⟩
  | cons j js ih =>
    constructor
    · intro ran
      rw [fetchField] at ran
      by_cases hit : j = k
      · rw [ite_eq_left hit,Runs.bind_iff] at ran
        obtain ⟨_,_,read,tail⟩ := ran
        obtain ⟨seen,rfl⟩ := TemporalWorld.lookup_iff.mp read
        obtain ⟨number,done⟩ := test_step.mp tail
        cases done; cases hit
        exact ⟨.last seen number,rfl⟩
      · rw [ite_eq_right hit,Runs.bind_iff] at ran
        obtain ⟨out,_,got,tail⟩ := ran
        obtain ⟨seen,step,rfl⟩ := TemporalFields.field_iff.mp got
        cases out with
        | range => cases tail
        | proceed =>
          obtain ⟨more,rfl⟩ := ih.mp tail
          exact ⟨.next hit seen step more,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h with
      | last read number =>
        rw [fetchField,ite_eq_left rfl]
        exact Runs.bind (TemporalWorld.lookup_iff.mpr ⟨read,rfl⟩) (test_step.mpr ⟨number,.done⟩)
      | next ne seen step more =>
        rw [fetchField,ite_eq_right ne]
        exact Runs.bind (TemporalFields.field_iff.mpr ⟨seen,step,rfl⟩) (ih.mpr ⟨more,rfl⟩)

theorem fetch_append (run : Trace (fetchField b xs k order) w v t) :
    Trace (fetchField b xs k (order ++ rest)) w v t := by
  obtain ⟨h,rfl⟩ := fetch_iff.mp (trace_iff.mp run)
  clear run
  refine trace_iff.mpr (fetch_iff.mpr ⟨?_,rfl⟩)
  induction h with
  | last seen n => exact .last seen n
  | next ne seen step _ ih => exact .next ne seen step ih

end JsProof.Test262.TemporalInfinityComposition
