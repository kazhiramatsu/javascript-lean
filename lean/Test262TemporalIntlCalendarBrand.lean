import Test262TemporalDurationOperandSyntax
import Test262TemporalTypesRead
import Test262TemporalStringPrecisionCall
import Test262TemporalTypesArray

/-!
Type checks for object calendar arguments. The internal calendar
value is independent of the five accepted Temporal brands. A missing brand
throws a fresh TypeError from the caller's realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIntlCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (Part Atom Bag TypeErrorInfo)
open TemporalDurationString (Stored Make allocate)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open IntrinsicOwn (Reads)
open Assign (bind_some_iff lengthKey indexKey)

inductive Service where
  | formatter | locale
  deriving DecidableEq, Lean.ToExpr

def Service.name : Service → String
  | .formatter => "DateTimeFormat"
  | .locale => "Locale"

def Service.label (f : Service) : V := .primitive (.text (ascii ("Intl." ++ f.name)))

/-- Object arm of ToTemporalCalendarIdentifier. No user-observable property
lookup occurs during this operation, even for a calendar-bearing Intl object. -/
def calendarBrand (v : Payload) : Bool :=
  match v.family with
  | .date | .dateTime | .monthDay | .yearMonth | .zonedDateTime => true
  | _ => false

def extract (w : World S) (i : ObjectId) (calendar : ObjectId → Option Text) :
    Outcome S Text :=
  match w.internal i with
  | none => (.typeError,w.heap)
  | some v =>
    if calendarBrand v then
      match calendar i with
      | some id => (.normal id,w.heap)
      | none => (.typeError,w.heap)
    else (.typeError,w.heap)

variable {S : Type} {w u t : World S} {r : Realm} {i : ObjectId} {v : Payload}

theorem unbranded (empty : w.internal i = none) (slots : ObjectId → Option Text) :
    extract w i slots = (.typeError,w.heap) := by
  rw [extract,empty]

theorem branded (actual : w.internal i = some v) (valid : calendarBrand v = true)
    {slots : ObjectId → Option Text} {id : Text} (seen : slots i = some id) :
    extract w i slots = (.normal id,w.heap) := by
  simp only [extract,actual,valid,ite_true,seen]

def ErrorReady (r : Realm) (e : TypeErrorInfo) (w : World S) :=
  ValueSlot w.heap e.proto "constructor" e.ctor ∧ e.ctor ≠ r.rangeCtor

theorem caught {e : TypeErrorInfo} (pre : ErrorReady r e w) :
    ∃ t, TemporalTypes.Caught r e w t .type ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,pres⟩ :=
    World.push_state w (TemporalInvalid.rangeObject (TemporalTypes.typed r e)) none
  obtain ⟨o,base,own⟩ := TemporalBrand.keeps pres pre.1
  refine ⟨_,⟨_,rfl,fresh,node,slot,?_⟩,pres⟩
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

end JsProof.Test262.TemporalIntlCalendar
