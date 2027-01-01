import FlowTemporalDurationStringInstruction

/-!
Composition runs on the same VM heap and passes the locations of the declared
objects from one prefix to the next. A partial prefix may contain declarations
alone. The final check is attached once, after every statement.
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

def compile (strict helper : Bool) (r : Realm) (s : Site) (state : Bindings) :
    List Statement → Code S Bindings
  | [] => .done state
  | item::tail => (instruction strict helper r s state item).bind fun next =>
      compile strict helper r s next tail

def Segment (strict helper : Bool) (r : Realm) (s : Site) (state : Bindings)
    (items : List Statement) (w : World S) (dest : Bindings) (t : World S) : Prop :=
  TemporalWorld.Trace (compile strict helper r s state items) w dest t

theorem cons_iff : Segment strict helper r s state (item::rest) w dest t ↔
    ∃ next mid, Step strict helper r s state w item next mid ∧
      Segment strict helper r s next rest mid dest t := by
  rw [Segment,compile,TemporalWorld.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_left' (TemporalWorld.trace_iff.trans instruction_iff)

theorem append : Segment strict helper r s state (items ++ rest) w dest t ↔
    ∃ next mid, Segment strict helper r s state items w next mid ∧
      Segment strict helper r s next rest mid dest t := by
  induction items generalizing w state with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun run => ⟨_,_,TemporalWorld.trace_iff.mpr .done,run⟩
    · rintro ⟨_,_,left,right⟩
      cases TemporalWorld.trace_iff.mp left
      exact right
  | cons item xs ih =>
    rw [List.cons_append,cons_iff]
    constructor
    · rintro ⟨_,_,one,more⟩
      obtain ⟨next,mid,steps,tail⟩ := ih.mp more
      exact ⟨next,mid,cons_iff.mpr ⟨_,_,one,steps⟩,tail⟩
    · rintro ⟨next,mid,left,right⟩
      obtain ⟨_,_,one,more⟩ := cons_iff.mp left
      exact ⟨_,_,one,ih.mpr ⟨_,_,more,right⟩⟩

def program (strict helper : Bool) (r : Realm) (s : Site) (state : Bindings)
    (items : List Statement) : Code S Unit :=
  (compile strict helper r s state items).bind fun next => ensure next.seen

def Executes (strict helper : Bool) (r : Realm) (s : Site) (state : Bindings)
    (items : List Statement) (w t : World S) :=
  TemporalWorld.Trace (program strict helper r s state items) w () t

theorem finished : Executes strict helper r s state items w t ↔
    ∃ dest, Segment strict helper r s state items w dest t ∧ dest.seen = true := by
  rw [Executes,program,TemporalWorld.bind_iff]
  constructor
  · rintro ⟨dest,_,portion,checked⟩
    obtain ⟨hit,rfl⟩ := ensure_iff.mp (TemporalWorld.trace_iff.mp checked)
    exact ⟨dest,portion,hit⟩
  · rintro ⟨dest,portion,hit⟩
    exact ⟨dest,t,portion,TemporalWorld.trace_iff.mpr (ensure_iff.mpr ⟨hit,rfl⟩)⟩

theorem appended : Executes strict helper r s state (items ++ rest) w t ↔
    ∃ next mid, Segment strict helper r s state items w next mid ∧
      Executes strict helper r s next rest mid t := by
  constructor
  · intro done
    obtain ⟨dest,run,seen⟩ := finished.mp done
    obtain ⟨next,mid,left,right⟩ := append.mp run
    exact ⟨next,mid,left,finished.mpr ⟨dest,right,seen⟩⟩
  · rintro ⟨next,mid,left,right⟩
    obtain ⟨dest,run,seen⟩ := finished.mp right
    exact finished.mpr ⟨dest,append.mpr ⟨next,mid,left,run⟩,seen⟩

end JsProof.Test262.TemporalDurationStringComposition
