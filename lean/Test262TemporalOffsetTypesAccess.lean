import Test262TemporalOffsetTypesFixtures
import Test262TemporalOffsetTypesConversion

/-!
The offset read follows monthCode and nanosecond. Once conversion
fails it cannot access second, timeZone or year. The record model
uses named property reads, with no enumeration of the literal.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

open TemporalInvalid (MemberLookup)
open TemporalRelativeReject (Operands)

theorem Bound.ready (h : Bound r b i j w) (yes : b.site.op.proto = true) :
    Ready r w b.site.family i := by
  cases b with
  | relative m => cases m with
    | compare => cases yes
    | round | total => exact h.1.ready
  | zoned a => cases a with
    | compare | create => cases yes
    | _ => exact Held.ready h

theorem Bound.operands (h : Bound r (.relative m) i j w) : Operands r w i j := by
  cases m with
  | compare =>
    exact ⟨⟨_,h.1,rfl,by decide⟩,⟨_,h.2,rfl,by decide⟩⟩
  | round | total =>
    have same : j = i := h.2
    subst j
    exact ⟨⟨_,h.1,rfl,by decide⟩,⟨_,h.1,rfl,by decide⟩⟩

def bag : TemporalTypes.Bag :=
  [(.timeZone,.text (ascii "UTC")),(.day,.int 28),(.month,.int 10),(.year,.int 2021)]

def prior : List Part := [.calendar,.day,.hour,.microsecond,.millisecond,.minute,
  .month,.monthCode,.nanosecond]

theorem order : TemporalTypes.order false .zonedDateTime =
    prior ++ [.offset,.second,.timeZone,.year] := rfl

structure Failure (w : World S) (r : Realm) (k : ObjectId) (nested : Bool) (v : V) : Prop where
  plain : w.internal k = none
  earlier : TemporalTypes.Access w k bag prior .proceed
  get : ∀ call, Get call w.heap k Part.offset.key (.object k) 2 (.normal v,w.heap)
  error : ToOffset w r v (expected nested v)
  stopped : Part.second ∉ prior ++ [Part.offset] ∧ Part.timeZone ∉ prior ++ [Part.offset] ∧
    Part.year ∉ prior ++ [Part.offset]

theorem failure (h : Home r te fn b w) (obj : Plain r bag .offset v w k)
    (bad : Rejected w r b.nested v) : Failure w r k b.nested v :=
  ⟨obj.noSlot,obj.before h.clean (by decide) rfl,fun _ =>
    ⟨_,Search.own obj.node (Object.own_put _ _ _),Objects.Read.data⟩,bad.convert h,by decide⟩

def GetMethod (r : Realm) (b : Entry) (w : World S) (i : ObjectId) :=
  b.site.op.proto = true → MemberLookup r b.site w i

theorem found (h : Home r te fn b w) (pair : Bound r b i j w) : GetMethod r b w i :=
  fun yes => TemporalInvalid.Ready.method (pair.ready yes) h.global.site yes

end JsProof.Test262.TemporalOffsetTypes
