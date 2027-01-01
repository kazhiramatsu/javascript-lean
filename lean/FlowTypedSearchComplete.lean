import FlowTypedSearchSite

/-!
The plan chooses its bytes before any search. The legacy witness
can use another sparse representation. Equality of all byte reads
transports both storage and every constructor callback.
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


def idle : Env := ⟨fun _ _ _ h => (.typeError,h),⟨[],()⟩,0⟩

def SafeSite (family : Family) (e : Element) (f : Factory) (le : Bool) (site : Site) :=
  ∀ a, Trace (prepare family e f le site) () a () →
    ∀ cb ∈ site.calls, Ready a (site.data.items family) cb

theorem unique {X : Type} {plan : Code Unit X} {x y : X}
    (one : Trace plan () x ()) (two : Trace plan () y ()) : x = y :=
  congrArg Prod.fst (Option.some.inj ((trace_iff.mp one).symm.trans (trace_iff.mp two)))

theorem nonempty {X : Type} {xs : List X} : xs.isEmpty = false ↔ xs ≠ [] := by
  cases xs with
  | nil => exact ⟨fun h => (nomatch h),fun h => False.elim (h rfl)⟩
  | cons => exact ⟨fun _ h => (nomatch h),fun _ => rfl⟩

theorem complete_iff :
    SafeSite family e f le site ∧
      (∀ env, Trace (sitePlan env host family e f le site) () () ()) ↔
    Complete family host e f le site := by
  constructor
  · rintro ⟨ready,actions⟩
    obtain ⟨a,prepared,ran⟩ := site_iff.mp (actions idle)
    obtain ⟨yes,mem,writes,stored,rfl⟩ := prepare_iff.mp prepared
    have madeHere := made writes
    refine ⟨nonempty.mp yes,mem,madeHere,slot madeHere host,stored,queries_iff.mp
      ⟨(execute_iff.mp ran).1,ready _ prepared,?_⟩⟩
    intro env
    obtain ⟨b,w,act⟩ := site_iff.mp (actions env)
    cases unique prepared w
    exact (execute_iff.mp act).2
  · rintro ⟨yes,mem,ready,_,stored,qs⟩
    obtain ⟨v,writes,eq⟩ := allocate_canonical (data:=site.data) (f:=f) ready
    have rev : TypedFill.Same mem v := fun i j => (eq i j).symm
    have setup : Trace (prepare family e f le site) () (physical site.data e f le v) () :=
      prepare_iff.mpr ⟨nonempty.mpr yes,v,writes,same_stored stored rev,rfl⟩
    have batch : Batch (site.data.items family) (physical site.data e f le v) host site.calls :=
      queries_iff.mpr (same_queries rev qs)
    refine ⟨?_,fun env => site_iff.mpr ⟨_,setup,execute_iff.mpr ⟨batch.1,batch.2.2 env⟩⟩⟩
    intro b w
    cases unique setup w
    exact batch.2.1

end JsProof.Test262.TypedSearchComposition
