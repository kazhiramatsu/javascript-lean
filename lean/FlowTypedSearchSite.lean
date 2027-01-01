import FlowTypedSearchStored

/-!
The VM binds the generated memory to the query block. Its detached
bit is local to one view. A site proof also certifies each possible
numeric key lookup under arbitrary caller and prototype choices.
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


variable {env : Env}

def execute (env : Env) (a : Snapshot) (col : Column) (host : Bool) (cs : List Call) :
    Code Unit Unit :=
  Flow.Linear.require (host = true → cs.length = 1) <|
    (isolate false (series host env a col cs)).bind fun pair =>
      Flow.Linear.require (pair.2 = host) (.done ())

theorem execute_iff :
    Trace (execute env a col host cs) () () () ↔
      (host = true → cs.length = 1) ∧ Trace (series host env a col cs) false () host := by
  rw [execute,required]
  refine and_congr_right fun _ => ?_
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,done⟩,⟨⟩,first,last⟩
    have eq : done = host := (require_iff.mp last).1
    cases eq
    exact Flow.VM.execution_iff.mpr (isolate_iff.mp first).1
  · intro run
    exact ⟨((),host),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp run,rfl⟩,
      require_iff.mpr ⟨rfl,.done⟩⟩

def prepare (family : Family) (e : Element) (f : Factory)
    (le : Bool) (site : Site) : Code Unit Snapshot :=
  Flow.Linear.require (site.calls.isEmpty = false) <|
    (allocate site.data e f le).bind fun mem =>
      let a := physical site.data e f le mem
      (inspect a (site.data.items family)).bind fun _ => .done a

theorem prepare_iff :
    Trace (prepare family e f le site) () a () ↔
      site.calls.isEmpty = false ∧ ∃ mem, Trace (allocate site.data e f le) () mem () ∧
        Stored (physical site.data e f le mem) (site.data.items family) ∧
        a = physical site.data e f le mem := by
  rw [prepare,required]
  refine and_congr_right fun _ => ?_
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨mem,⟨⟩,allocated,set⟩
    obtain ⟨⟨⟩,⟨⟩,checked,done⟩ := Flow.Runs.bind_iff.mp set
    cases done
    exact ⟨mem,Flow.VM.execution_iff.mpr allocated,inspect_iff.mp (Flow.VM.execution_iff.mpr checked),rfl⟩
  · rintro ⟨mem,allocated,stored,rfl⟩
    exact ⟨mem,(),Flow.VM.execution_iff.mp allocated,Flow.Runs.bind_iff.mpr
      ⟨(),(),Flow.VM.execution_iff.mp (inspect_iff.mpr stored),.done⟩⟩

def sitePlan (env : Env) (host : Bool) (family : Family) (e : Element) (f : Factory)
    (le : Bool) (site : Site) : Code Unit Unit :=
  (prepare family e f le site).bind fun a =>
    execute env a (site.data.items family) host site.calls

theorem site_iff :
    Trace (sitePlan env host family e f le site) () () () ↔
      ∃ a, Trace (prepare family e f le site) () a () ∧
        Trace (execute env a (site.data.items family) host site.calls) () () () := by
  rw [Trace,Flow.VM.execution_iff,sitePlan,Flow.Runs.bind_iff]
  exact ⟨fun ⟨a,⟨⟩,start,tail⟩ => ⟨a,Flow.VM.execution_iff.mpr start,Flow.VM.execution_iff.mpr tail⟩,
    fun ⟨a,start,tail⟩ => ⟨a,(),Flow.VM.execution_iff.mp start,Flow.VM.execution_iff.mp tail⟩⟩

end JsProof.Test262.TypedSearchComposition
