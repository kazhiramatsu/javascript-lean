import FlowTypedJoinGrowthResize
import FlowTypedArrayVisits

/-! Each constructor occurrence is visited independently for the
fixed and tracking views, under both byte order choices. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinGrowthComposition
open TypedJoinGrowth
open Objects.Resizable (Block)
open TypedJoinDetach (initial source changed)
open TypedJoinDetachComposition (primitive primitive_iff interleave interleave_iff execute_iff finished_iff)
open TypedStorage (Indexed indexed_iff)
open TypedRangeComposition (Linked member member_iff)
open TypedResizeComposition (adjust adjust_iff)
open TypedCtorNewComposition (expect expect_iff)
open Objects (Heap)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
open Values (Text)
open GeneratorMeta (V)
variable {S : Type} {a : Snapshot} {w : Witness} {e : Element} {f : Factory}
  {le : Bool} {mem : Bytes} {v : V} {out : Objects.Completion Text} {c : Case} {b : Block}
variable {p : TypedJoinGrowth.Program}

def Trial (c : Case) (le : Bool) (kinds : List Element) :=
  Trace (Flow.Series.compile (member "join" TypedJoin.method) kinds) () () () ∧
    ∀ e ∈ kinds, Conditions c e le

theorem trial_iff {kinds : List Element} :
    Trial c le kinds ↔ TypedArrayFamily.Visits (fun e => Runs c e le) kinds := by
  rw [Trial,TypedArrayVisits.each,TypedArrayFamily.visits_iff]
  exact ⟨fun ⟨run,need⟩ e j => run_iff.mp ⟨run e j,need e j⟩,
    fun all => ⟨fun e j => (run_iff.mpr (all e j)).1,fun e j => (run_iff.mpr (all e j)).2⟩⟩

def Every (c : Case) := ∀ le enabled, Trial c le (ForOf.Resize.constructors enabled)

theorem every_iff : Every c ↔ All c :=
  forall_congr' fun _ => forall_congr' fun _ => trial_iff

def Checked (p : TypedJoinGrowth.Program) := Every p.fixed ∧ Every p.tracking

theorem checked_iff : Checked p ↔ Passed p := and_congr every_iff every_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedJoinGrowth.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedJoinGrowth.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedJoinGrowthComposition
