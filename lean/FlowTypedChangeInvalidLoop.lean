import FlowTypedChangeInvalidTable

/-! Every call sees the same intrinsic method table. The absent-slot
branch leaves that state intact for the next key. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalidComposition
open TypedChangeInvalid
open TypedArrayFamily (Family Factory Features)
open Objects (Object Key Calls Heap)
open Objects.TypedArrays (Element)
open GeneratorMeta (V)
open Flow.Linear (Code machine require require_iff isolate isolate_iff)
open DataViewFlow (Trace)
open TypedArrayBrandComposition (send send_iff)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {f : Factory} {p : TypedChangeInvalid.Program} {m : Method}
  {o u : Object} {k : Key} {rows : Table} {v : V} {d : Bool}
variable {xs : List Key} {cb : Calls Unit}

def Keys (o : Object) (xs : List Key) := ∀ k ∈ xs, Field o k

theorem keys_iff :
    (Keys o xs ∧ Trace (Flow.Series.compile (check m cb o) xs) realm () realm) ↔
    ∀ k ∈ xs, Each m o k := by
  induction xs with
  | nil =>
    exact ⟨fun _ k hit => (nomatch hit),
      fun _ => ⟨fun k hit => (nomatch hit),Flow.VM.execution_iff.mpr .done⟩⟩
  | cons x xs ih =>
    rw [Trace,Flow.VM.execution_iff,Flow.Series.cons]
    constructor
    · rintro ⟨all,t,head,tail⟩
      obtain ⟨s,v,eq,has,missing⟩ := all x (.head _)
      obtain ⟨bad,rfl⟩ := (check_iff has).mp (Flow.VM.execution_iff.mpr head)
      intro k hit
      cases hit with
      | head => exact ⟨s,v,eq,has,fun _ => ⟨_,.own rfl has,.data⟩,missing,bad⟩
      | tail _ member => exact ih.mp ⟨fun a h => all a (.tail _ h),
          Flow.VM.execution_iff.mpr tail⟩ k member
    · intro all
      obtain ⟨s,v,eq,has,_,missing,bad⟩ := all x (.head _)
      obtain ⟨rest,tail⟩ := ih.mpr (fun k hit => all k (.tail _ hit))
      refine ⟨?_,realm,Flow.VM.execution_iff.mp ((check_iff has).mpr ⟨bad,rfl⟩),
        Flow.VM.execution_iff.mp tail⟩
      intro k hit
      cases hit with
      | head => exact ⟨s,v,eq,has,missing⟩
      | tail _ member => exact rest k member

def Borrowed (m : Method) (xs : Table) :=
  ∃ o, Trace (Flow.Series.compile write xs) {} () o ∧
    o.ownKeys.Pairwise (fun a b => a.rank ≤ b.rank) ∧ o.ownKeys.Nodup ∧
    (∀ k, k ∈ o.ownKeys ↔ (o.own k).isSome = true) ∧ Keys o o.ownKeys ∧
    ∀ cb, Trace (Flow.Series.compile (check m cb o) o.ownKeys) realm () realm

theorem loop_iff : Borrowed m rows ↔ Loop m (record {} rows) := by
  constructor
  · rintro ⟨a,filled,sorted,unique,covers,fields,all⟩
    obtain rfl := record_iff.mp filled
    exact ⟨sorted,unique,covers,keys_iff.mp ⟨fields,all fun _ _ _ s => (.typeError,s)⟩⟩
  · intro ok
    refine ⟨_,record_iff.mpr rfl,ok.sorted,ok.unique,ok.covers,?_,?_⟩
    · exact ((keys_iff (cb:=fun _ _ _ s => (.typeError,s))).mpr ok.visits).1
    · exact fun _ => (keys_iff.mpr ok.visits).2

end JsProof.Test262.TypedChangeInvalidComposition
