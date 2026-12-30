import Test262TemporalComposeEventsFields

/-!
Keep the argument mode as an index in the result relation.
A successfully computed payload must be valid before the result
object is allocated. All accepted operations use prototype methods.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalComposeEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (numeric Converted converted computed Resolved resolved accesses
  Fresh)
open TemporalBagEvents.Read (binding clear compare empty bag array)

def produce (v : Payload) (b : Bag) : Mode → Option Payload
  | .combine | .replace => join v b false
  | .nested _ => join v b true
  | .day => complete v b .day
  | .year => complete v b .year
  | .zone => inUTC v b

inductive Result (v : Payload) (b : Bag) (out : Payload) : Mode → Prop where
  | combine : Joined v b false out → Result v b out .combine
  | replace : Joined v b false out → Result v b out .replace
  | nested {outer} : Joined v b true out → Result v b out (.nested outer)
  | day : Completed v b .day out → Result v b out .day
  | year : Completed v b .year out → Result v b out .year
  | zone : Zoned v b out → Result v b out .zone

variable {v out : Payload} {b : Bag} {mode : Mode}

theorem produced (ok : produce v b mode = some out) : Result v b out mode := by
  cases mode with
  | combine => exact .combine (joined ok)
  | replace => exact .replace (joined ok)
  | nested => exact .nested (joined ok)
  | day => exact .day (completed ok)
  | year => exact .year (completed ok)
  | zone => exact .zone (zoned ok)

theorem Result.valid (ok : Result v b out mode) : out.valid = true := by
  cases ok with
  | combine h | replace h | nested h => exact h.valid
  | day h | year h =>
    obtain ⟨_,_,_,_,done⟩ := h
    exact done.valid
  | zone h =>
    obtain ⟨_,_,_,_,done⟩ := h
    exact done.valid

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

structure Program where
  name : String
  input : Input
  mode : Mode
  fields : Bag
  seen : Events
  deriving Repr, Lean.ToExpr

def Program.site (p : Program) : Site := ⟨p.input.family,p.mode.method⟩

theorem method (p : Program) : p.site.op.proto = true := by
  unfold Program.site
  cases p.mode <;> rfl

end JsProof.Test262.TemporalComposeEvents
