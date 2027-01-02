import FlowTypedCtorIndexRow
import FlowTypedDenseVisits
import FlowTypedArrayVisits

/-! The immutable input rows share one receiver and one forEach log.
A separate final check handles the alignment of the boolean offset. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndexComposition
open TypedCtorIndex
open Objects.TypedArrays (Element)
open Objects.ArrayCallback.Dense (Table.atRow)
open TypedArrayStates (bufferId targetId)
open TypedArrayFamily (Factory Features address)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
variable {e : Element} {x : Values.Number} {r : Row} {p : TypedCtorIndex.Program}
  {i n : Nat} {b : Backing} {le : Bool}
open TypedDenseVisits (Loop loop_iff logOf rows rows_iff)
open TypedArrayVisits (visit visit_iff)

def sample (p : TypedCtorIndex.Program) (le : Bool) (e : Element) : Code Unit Unit :=
  (rows (logOf p.rows) (row p e le) 0 p.rows).bind fun _ => extra e p.path p.branch

def TableRun (p : TypedCtorIndex.Program) (e : Element) :=
  Loop Row.literal p.rows {} {} noCall (checked p e)

theorem sample_iff :
    (TableRun p e ∧ ∀ le, Trace (sample p le e) () () ()) ↔ Executed p e := by
  constructor
  · rintro ⟨loop,all⟩
    exact ⟨TypedCtorProto.ready e,loop_iff.mp loop,fun i r hit =>
        row_iff.mp fun le => rows_iff.mp (followed.mp (all le)).1 i r hit,
      extra_iff.mp (followed.mp (all false)).2⟩
  · intro run
    exact ⟨loop_iff.mpr run.loop,fun le => followed.mpr
      ⟨rows_iff.mpr fun i r hit => row_iff.mpr (run.all i r hit) le,extra_iff.mpr run.after⟩⟩

def Roster (p : TypedCtorIndex.Program) (kinds : List Element) :=
  (∀ e ∈ kinds, TableRun p e) ∧ ∀ le, Trace (visit (sample p le) kinds) () kinds ()

theorem roster_iff {kinds : List Element} :
    Roster p kinds ↔ TypedArrayFamily.Visits (Executed p) kinds := by
  rw [TypedArrayFamily.visits_iff]
  constructor
  · rintro ⟨tables,run⟩ e member
    exact sample_iff.mp ⟨tables e member,fun le => (visit_iff.mp (run le)).2 e member⟩
  · intro all
    exact ⟨fun e m => (sample_iff.mpr (all e m)).1,
      fun le => visit_iff.mpr ⟨rfl,fun e m => (sample_iff.mpr (all e m)).2 le⟩⟩

def Checked (p : TypedCtorIndex.Program) :=
  0 < p.rows.length ∧ ∀ (flags : Features) half,
    flags.direct = [.passthrough] ∧ Roster p (p.family.elements half)

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · exact fun ⟨more,run⟩ => ⟨more,fun flags half =>
      ⟨(run flags half).1,roster_iff.mp (run flags half).2⟩⟩
  · exact fun run => ⟨run.nonempty,fun flags half =>
      ⟨(run.helpers flags half).1,roster_iff.mpr (run.helpers flags half).2⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCtorIndex.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedCtorIndex.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedCtorIndexComposition
