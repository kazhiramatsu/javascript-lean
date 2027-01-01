import FlowTemporalDurationStringCompare

/-!
Variable lookup reads the declared payload and a live address carrying it.
With the binding invariant this reduces to using the original object without
a heap search or any arbitration over acceptable comparison results.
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

def resolve (r : Realm) (e : Env) (loc : Locations) (name : String) : Code S (Payload × ObjectId) :=
  (pick (TemporalDurationString.lookup e name)).bind fun x =>
    .read fun w =>
      (pick (locate r w x (loc name))).bind fun i => .done (x,i)

theorem resolve_iff :
    Flow.Runs sys (resolve r e loc name) w (x,i) t ↔
    TemporalDurationString.lookup e name = some x ∧ locate r w x (loc name) = some i ∧ w = t := by
  rw [resolve,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,tail⟩
    obtain ⟨key,rfl⟩ := pick_iff.mp got
    rw [Flow.Runs.read_iff,Flow.Runs.bind_iff] at tail
    obtain ⟨_,_,hit,returned⟩ := tail
    obtain ⟨address,rfl⟩ := pick_iff.mp hit
    cases returned
    exact ⟨key,address,rfl⟩
  · rintro ⟨key,address,rfl⟩
    exact ⟨x,w,pick_iff.mpr ⟨key,rfl⟩,Flow.Runs.read_iff.mpr
      (Flow.Runs.bind_iff.mpr ⟨i,w,pick_iff.mpr ⟨address,rfl⟩,.done⟩)⟩

theorem resolved_at (live : Exact r w e loc) :
    Flow.Runs sys (resolve r e loc name) w (x,i) t ↔
    TemporalDurationString.lookup e name = some x ∧ loc name = i ∧ w = t := by
  rw [resolve_iff]
  refine and_congr_right fun hit => ?_
  rw [preferred_name live hit,Option.some.injEq]

open TemporalInvalidComposition (member member_step gate gate_iff)

def dispatch (r : Realm) (s : Site) (i : ObjectId) (arg : Argument) : Code S Unit :=
  seq (member r s i) (gate s i [.primitive (.text arg.value)])

theorem dispatch_iff :
    Flow.Runs sys (dispatch r s i arg) w () t ↔
      TemporalInvalid.MemberLookup r s w i ∧
      TemporalInvalid.Enters s w i [.primitive (.text arg.value)] ∧ w = t := by
  rw [dispatch,member_step,gate_iff]

def move (r : Realm) (sub : Bool) (x : Payload) (d : Duration) : Code S (Payload × ObjectId) :=
  (pick (DurationTime.shift x sub d)).bind fun y =>
    (make r y).bind fun k => .done (y,k)

theorem move_iff : Flow.Runs sys (move r sub x d) w (y,j) t ↔
    DurationTime.Shift sub d x y ∧ Make r w y j t := by
  rw [move,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,changed,tail⟩
    obtain ⟨step,rfl⟩ := pick_iff.mp changed
    obtain ⟨_,_,made,returned⟩ := Flow.Runs.bind_iff.mp tail
    cases returned
    exact ⟨TemporalDurationMath.shift_iff.mp step,make_iff.mp made⟩
  · rintro ⟨step,made⟩
    exact ⟨y,w,pick_iff.mpr ⟨TemporalDurationMath.shift_iff.mpr step,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨j,t,make_iff.mpr made,.done⟩⟩

end JsProof.Test262.TemporalDurationStringComposition
