import Test262TemporalRelativeRejectRealm

/-!
The named calendar record is evaluated before the options literal.
The conversion stops at its first Get on calendar. The outer options
trace ends at relativeTo, even when the literal also contains unit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeReject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.RelativeReject (Form fails Denied dispatch)
open TemporalInvalid (Realm Site Live Row Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag)
open GeneratorMeta (V key ascii guarded unpack)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {a : Action} {x : Text} {strict : Bool}

def calendarBag (s : Text) : TemporalTypes.Bag :=
  [(.calendar,.text s),(.day,.int 1),(.monthCode,.text (ascii "M11")),(.year,.int 2019)]

inductive Build (r : Realm) (w : World S) (s : Text) : Form → V → World S → Prop where
  | string : Build r w s .string (.primitive (.text s)) w
  | calendar {id : ObjectId} {v : World S} : TemporalTypes.Made r w (calendarBag s) id v →
      Build r w s .calendar (.object id) v

def Inspect (r : Realm) (w : World S) (s : Text) (f : Form) (value : V) : Prop :=
  match f with
  | .string => value = Value.primitive (.text s)
  | .calendar => ∃ id : ObjectId, value = Value.object id ∧ TemporalTypes.Stored r (calendarBag s) id w ∧
      TemporalTypes.Seen w id .calendar (some (.text s))

theorem build (home : Home r fn a w) (x : Text) :
    ∃ value t, Build r w x a.form value t ∧ w.extendsHeap t ∧
      ∀ z, t.extendsHeap z → Inspect r z x a.form value := by
  cases f : a.form with
  | string => exact ⟨_,_,.string,World.unchanged _,fun _ _ => rfl⟩
  | calendar =>
    obtain ⟨k,t,made,stored,wt⟩ := TemporalTypes.made r w (calendarBag x)
    refine ⟨_,_,.calendar made,wt,?_⟩
    intro z tz
    have after := stored.preserved tz
    exact ⟨_,rfl,after,after.read (home.fields.preserved (World.append wt tz)) .calendar⟩

def Earlier (w : World S) (id : ObjectId) (a : Action) (x : V) :=
  a.method = .round → TemporalPrecision.Seen w id (a.options x) .largestUnit ∧
    (a.options x).lookup .largestUnit = .primitive (.text a.unit) ∧
    Options.read false a.unit .largestUnit = .next

def trace : Method → List Options.Field
  | .round => [.largestUnit,.relativeTo]
  | _ => [.relativeTo]

structure Access (r : Realm) (w : World S) (id : ObjectId) (a : Action) (x : V) (s : Text) :
    Prop where
  previous : Earlier w id a x
  relative : TemporalPrecision.Seen w id (a.options x) .relativeTo
  value : (a.options x).lookup .relativeTo = x
  conversion : Inspect r w s a.form x
  stops : Options.Field.unit ∉ trace a.method ∧ Options.Field.roundingIncrement ∉ trace a.method

theorem access {value : V} (h : Home r fn a w) (ok : a.checked = true)
    (node : w.heap.node i = some ((a.options value).object r fn))
    (checked : Inspect r w x a.form value) : Access r w i a value x := by
  have seen := TemporalPrecision.visible h.clean node
  refine ⟨?_,seen _,rfl,checked,?_⟩
  · intro round
    have unit := (Bool.and_eq_true_iff.mp ok).2
    rw [round] at unit
    exact ⟨seen _,by rw [Action.options,round];rfl,of_decide_eq_true unit⟩
  · cases a.method <;> decide

end JsProof.Test262.TemporalRelativeReject
