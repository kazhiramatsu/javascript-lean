import ObjectTemporalCalendarOrderRule
import Test262TemporalDurationOrder
import ObjectTemporalStrings

/-!
Provide the PlainDate constructor and its static from method in the Duration.compare realm. The date source may be a validated constructor call or a complete ISO string accepted by the existing date parser.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration)
open TemporalRound (Point Held Created)
open TemporalDurationOrder (Names Agrees Expect find realmKey)
open TemporalPrecision (Bag Seen)
open CalendarOrder (compareAt Compared)
open GeneratorMeta (V key ascii unpack)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {day : Date} {x : String} {s : Text}

structure Ready (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S) : Prop where
  base : Scope r e fn realmKey w
  date : ∃ owner read, TemporalBuiltin.ValueSlot w.heap r.root "PlainDate" owner ∧
    TemporalBuiltin.PrototypeSlot w.heap owner (r.prototype .date) ∧
    TemporalBuiltin.ValueSlot w.heap owner "from" read ∧ r.calls owner = true ∧ r.calls read = true

theorem Ready.keep (h : Ready r e fn w) (ext : w.extendsHeap z) : Ready r e fn z := by
  obtain ⟨i,j,obj,proto,method,ctor,read⟩ := h.date
  exact ⟨h.base.keep ext,i,j,TemporalBrand.keeps ext obj,TemporalBrand.keeps ext proto,
    TemporalBrand.keeps ext method,ctor,read⟩

open TemporalRelativeCalendar.Example (realm world root dateOwner)
theorem exampleHeap : Ready realm ⟨8,9⟩ 11 (world realmKey.method.site) :=
  ⟨TemporalRelativeCalendar.Example.scope realmKey,12,18,⟨root,rfl,rfl⟩,⟨dateOwner,rfl,rfl⟩,
    ⟨dateOwner,rfl,rfl⟩,rfl,rfl⟩

inductive Source where
  | construct (arg : Input)
  | fromString (text : Text)
  deriving Lean.ToExpr

def datePoint (p : Date) : Point := ⟨.date p,0⟩

def readDate : Source → Option Date
  | .construct arg => do
    let ⟨.date p,0⟩ ← TemporalRound.prepare arg | none
    return p
  | .fromString text => do
    let ⟨.date p,.utc⟩ ← ISO.convert .date text | none
    return p

inductive Meaning : Source → Date → Prop where
  | build {arg p} : TemporalRound.Converted arg (datePoint p) → Meaning (.construct arg) p
  | parse {text p} : ISO.Parsed .date text ⟨.date p,.utc⟩ → Meaning (.fromString text) p

theorem meaning {src} (hit : readDate src = some day) : Meaning src day := by
  cases src <;> unfold readDate at hit
  · obtain ⟨pt,ok,tail⟩ := unpack hit
    split at tail
    · cases tail
      exact .build (TemporalRound.converted ok)
    · cases tail
  · obtain ⟨pt,ok,tail⟩ := unpack hit
    split at tail
    · cases tail
      exact .parse (ISO.parsed ok)
    · cases tail

end JsProof.Test262.TemporalCalendarOrder
