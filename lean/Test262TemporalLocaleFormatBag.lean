import Test262TemporalLocaleFormatSyntax

/-!
Build the actual option object from its own property list. For the
component and style fields in this projection prove that lookup yields
the value used by the normalized request. Distinguish undefined data
properties, null-prototype bags, and inherited absence.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLocaleFormat
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Style create format target)
open TemporalStringPrecision (Saved Bound)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {p : Program}
  {i j : ObjectId} {v : Payload} {b : Bag} {c : Calendar} {q : Request} {a : Call}
  {x : Text} {e : Expected} {strict : Bool}

inductive KeyPart where
  | calendar | timeZone | dateStyle | timeStyle | component (part : LocaleFormat.Part)
  deriving DecidableEq

def KeyPart.name : KeyPart → String
  | .calendar => "calendar"
  | .timeZone => "timeZone"
  | .dateStyle => "dateStyle"
  | .timeStyle => "timeStyle"
  | .component .year => "year"
  | .component .month => "month"
  | .component .day => "day"
  | .component .hour => "hour"
  | .component .minute => "minute"
  | .component .second => "second"
  | .component .shortZone => "timeZoneName"
  | .component .shortWeekday => "weekday"
  | .component .shortEra => "era"
  | .component .shortPeriod => "dayPeriod"
  | .component .fractionalThree => "fractionalSecondDigits"

def componentValue : LocaleFormat.Part → V
  | .shortZone | .shortWeekday | .shortEra | .shortPeriod => text (ascii "short")
  | .fractionalThree => .primitive (.number (.ofNat 3))
  | _ => text (ascii "numeric")

def styleText : Style → Text
  | .short => ascii "short"
  | .full => ascii "full"

def styleValue (s : Option Style) := (s.map fun x => text (styleText x)).getD Value.undef

def optionValue (o : LocaleFormat.Options) : KeyPart → V
  | .calendar => if o.iso then text ISO.isoId else .undef
  | .timeZone => if o.zone = some .utc then text (ascii "UTC") else .undef
  | .dateStyle => styleValue o.dateStyle
  | .timeStyle => styleValue o.timeStyle
  | .component k => if o.components.contains k then
      componentValue k else .undef

def Bag.entries : Bag → List (KeyPart × V)
  | .iso => [(.calendar,text ISO.isoId)]
  | .date s => [(.dateStyle,styleValue s)]
  | .time s => [(.timeStyle,styleValue s)]
  | .onDate p s => [(.component p,componentValue p),(.dateStyle,styleValue s)]
  | .onTime p s => [(.component p,componentValue p),(.timeStyle,styleValue s)]
  | .both => [(.dateStyle,styleValue (some .full)),(.timeStyle,styleValue (some .full))]
  | .zoned =>
    [(.component .year,text (ascii "numeric")),(.component .month,text (ascii "numeric")),
     (.component .day,text (ascii "numeric")),(.component .hour,text (ascii "numeric")),
     (.component .minute,text (ascii "numeric")),(.component .second,text (ascii "numeric")),
     (.component .shortZone,text (ascii "short")),(.timeZone,text (ascii "UTC"))]
  | _ => []

def Bag.proto (r : Realm) : Bag → Option ObjectId
  | .absent | .missing | .emptyNull => none
  | _ => some r.objectProto

def Bag.object (r : Realm) (b : Bag) : Object :=
  b.entries.foldl (fun obj entry => obj.put (key entry.1.name) (.fresh entry.2))
    {prototype := b.proto r}

def prop (b : Bag) (k : KeyPart) : Option V :=
  (b.entries.lookup k)

theorem parent (r : Realm) (b : Bag) : (b.object r).prototype = b.proto r := by
  cases b <;> rfl

theorem own (r : Realm) (b : Bag) (k : KeyPart) :
    (b.object r).own (key k.name) = (prop b k).map Descriptor.fresh := by
  cases b with
  | onDate p _ | onTime p _ =>
    cases k with
    | component q => cases p <;> cases q <;> rfl
    | _ => cases p <;> rfl
  | _ =>
    cases k with
    | component q => cases q <;> rfl
    | _ => rfl

theorem lookup (b : Bag) (k : KeyPart) :
    (prop b k).getD .undef = optionValue b.options k := by
  cases b with
  | onDate p _ | onTime p _ =>
    cases k with
    | component q => cases p <;> cases q <;> rfl
    | _ => cases p <;> rfl
  | _ =>
    cases k with
    | component q => cases q <;> rfl
    | _ => rfl

end JsProof.Test262.TemporalLocaleFormat
