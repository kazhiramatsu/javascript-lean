import FlowTemporalDurationStringSegment

/-!
The old witness keeps only the payload environment. Project the location
map away in one direction and rebuild it in the other, without changing
any intermediate heap. The theorem works from partial environments too.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationStringComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Argument Call Query Statement Make Stored Ambient Expect Observed
  Converted Invocation Epoch Left Compared Env fresh reserve Answer Runs Locals)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}
  {p : TemporalDurationString.Program} {q : Query} {arg : Argument} {op : Call}
open TemporalShiftSeries (Locations put)
variable {loc : Locations} {flag : Bool} {items rest : List Statement}
variable {item : Statement}
variable {state dest : Bindings}

theorem project (run : Segment strict helper r s state items w dest t)
    (yes : dest.seen = true) :
    Runs strict helper r s state.seen state.env w items t := by
  induction items generalizing w state with
  | nil =>
    cases TemporalWorld.trace_iff.mp run
    rw [yes]
    exact .done
  | cons item rest ih =>
    obtain ⟨_,_,step,tail⟩ := cons_iff.mp run
    cases step with
    | bind fresh family read valid made => exact .bind fresh family read valid made (ih tail)
    | observe seen reserve => exact .observe seen reserve (ih tail)

theorem reify (run : Runs strict helper r s flag e w items t) (loc : Locations) :
    Executes strict helper r s ⟨flag,e,loc⟩ items w t := by
  induction run generalizing loc with
  | done => exact finished.mpr ⟨_,TemporalWorld.trace_iff.mpr .done,rfl⟩
  | @bind flag en n input y a b c id rest fresh family read valid made _ ih =>
    obtain ⟨dest,tail,seen⟩ := finished.mp (ih (put loc n id))
    exact finished.mpr ⟨dest,cons_iff.mpr ⟨_,_,.bind fresh family read valid made,tail⟩,seen⟩
  | observe done bound _ ih =>
    obtain ⟨dest,tail,seen⟩ := finished.mp (ih loc)
    exact finished.mpr ⟨dest,cons_iff.mpr ⟨_,_,.observe done bound,tail⟩,seen⟩

theorem execution_iff : Executes strict helper r s state items w t ↔
    Runs strict helper r s state.seen state.env w items t := by
  constructor
  · intro run
    obtain ⟨_,portion,seen⟩ := finished.mp run
    exact project portion seen
  · intro ok
    exact reify ok state.loc

theorem computed :
    TemporalPlans.evaluate (program strict helper r s state items) w = some ((),t) ↔
      Runs strict helper r s state.seen state.env w items t :=
  TemporalPlans.computed.symm.trans execution_iff

theorem unique (one : Executes strict helper r s state items w t)
    (two : Runs strict helper r s state.seen state.env w items u) : t = u :=
  (Prod.mk.inj (Option.some.inj
    ((computed.mpr (execution_iff.mp one)).symm.trans (computed (state := state) |>.mpr two)))).2

end JsProof.Test262.TemporalDurationStringComposition
