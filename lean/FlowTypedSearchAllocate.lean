import FlowTypedSearchTransfer
import FlowTypedFillPrepare

/-!
Generate the source literal and the destination byte map without
supplying either as an input. A relational source initializer gives
one operational replay agreeing with it at all byte locations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}
open TypedSearch
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
variable {cb : Call} {a : Snapshot} {col : Column} {cs ds : List Call}
  {host : Bool} {origin : From} {response : Response}
open TypedArrays (Element Witness)
open TypedArrayFamily (Features Family Factory Visits)
open DataViews (Bytes)
open TypedArrayFactoryComposition (followed required)
variable {e : Element} {f : Factory} {le : Bool} {family : Family} {data : Data}
  {mem : Bytes} {site : Site} {sites : List Site} {pr : TypedSearch.Program} {strict : Bool}


open TypedCtorNew (Made)

def source : Data → Code Unit Unit
  | .list xs =>
    fetch (Arrays.literal (some 0) (TypedCtorNew.slots xs)) fun a =>
      Flow.Linear.require (Arrays.lengthOf a = some (xs.length,true)) (.done ())
  | _ => .done ()

theorem source_iff :
    Trace (source data) () () () ↔ data.source.allocation e := by
  cases data with
  | empty | count => exact ⟨fun _ => trivial,fun _ => Flow.VM.execution_iff.mpr .done⟩
  | list xs =>
    change _ ↔ TypedCtorNew.Dense xs
    rw [source]
    constructor
    · intro trace
      cases made : Arrays.literal (some 0) (TypedCtorNew.slots xs) with
      | none =>
        rw [made] at trace
        cases Flow.VM.execution_iff.mp trace
      | some a =>
        rw [made,fetch,required] at trace
        refine ⟨a,made,trace.1,?_⟩
        have limit : xs.length ≤ Arrays.maxLength := by
          rw [Arrays.literal,TypedCtorNew.slots,List.length_map] at made
          split at made
          next small => exact small
          next => cases made
        intro idx x seen
        have inside := TypedArrayIndex.in_range.mp ⟨x,seen⟩
        have defined := Arrays.literal_slot made idx (Nat.lt_of_lt_of_le inside limit)
        rw [TypedCtorNew.indexed,seen] at defined
        exact ⟨_,.own rfl defined,.data⟩
    · rintro ⟨a,made,ok,_⟩
      rw [made,fetch,required]
      exact ⟨ok,Flow.VM.execution_iff.mpr .done⟩

def allocate (data : Data) (e : Element) (f : Factory) (le : Bool) : Code Unit Bytes :=
  (source data).bind fun _ => TypedFill.prepare (data.source.sample e) e (data.factory f) le

theorem made (ran : Trace (allocate data e f le) () mem ()) :
    Made data.source e (data.factory f) le mem := by
  obtain ⟨start,writes⟩ := followed.mp ran
  exact ⟨source_iff.mp start,TypedFill.prepared writes,TypedCtorNew.projected _ _ rfl⟩

theorem allocate_canonical (ready : Made data.source e (data.factory f) le mem) :
    ∃ actual, Trace (allocate data e f le) () actual () ∧ TypedFill.Same actual mem := by
  obtain ⟨out,ran,same⟩ := TypedFill.realize ready.physical
  exact ⟨out,followed.mpr ⟨(source_iff (e := e)).mpr ready.setup,ran⟩,same⟩

theorem unique_bytes {another : Bytes}
    (one : Trace (allocate data e f le) () mem ())
    (two : Trace (allocate data e f le) () another ()) :
    mem = another :=
  congrArg Prod.fst (Option.some.inj ((trace_iff.mp one).symm.trans (trace_iff.mp two)))

end JsProof.Test262.TypedSearchComposition
