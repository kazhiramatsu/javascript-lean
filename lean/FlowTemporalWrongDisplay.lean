import FlowTemporalWrongMessage

/-!
Compute the message from independent heap reads. A missing or skipped
toString triggers valueOf. Lookup of the tag must still be performed
when the fallback rendering would produce the same string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalWorld (lookup_iff checkAt checkAt_iff)
open TemporalFields (unbranded unbranded_iff)
open Conversion (toStringKey valueOfKey)

theorem unit_step {first next : Code S Unit} {P : World S → Prop}
    (access : ∀ {w t}, Runs sys first w () t ↔ P w ∧ w = t) :
    Runs sys (seq first next) w () t ↔ P w ∧ Runs sys next w () t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,got,after⟩
    obtain ⟨yes,rfl⟩ := access.mp got
    exact ⟨yes,after⟩
  · exact fun ⟨yes,after⟩ => ⟨_,access.mpr ⟨yes,rfl⟩,after⟩

def tag (i : ObjectId) : Code S Unit :=
  (TemporalWorld.lookup 2 i Tagging.tagKey).bind fun actual =>
    ensure (decide (Tagging.render (Tagging.builtin false {}) actual = str "[object Object]"))

theorem tag_iff : Runs sys (tag i) w () t ↔ Tag w i (str "[object Object]") ∧ w = t := by
  rw [tag,Runs.bind_iff]
  constructor
  · rintro ⟨value,_,got,seen⟩
    obtain ⟨read,rfl⟩ := lookup_iff.mp got
    obtain ⟨ok,rfl⟩ := ensure_iff.mp seen
    exact ⟨⟨value,read,of_decide_eq_true ok⟩,rfl⟩
  · rintro ⟨⟨value,read,tagged⟩,rfl⟩
    exact ⟨_,_,lookup_iff.mpr ⟨read,rfl⟩,ensure_iff.mpr ⟨decide_eq_true tagged,rfl⟩⟩

def method (i fn : ObjectId) : Code S Unit :=
  (TemporalWorld.lookup 2 i toStringKey).bind fun first =>
    if first = .object fn then .done () else checkAt 2 i valueOfKey (.object fn)

theorem method_iff : Runs sys (method i fn) w () t ↔ Method w i fn ∧ w = t := by
  rw [method,Runs.bind_iff]
  constructor
  · rintro ⟨value,_,got,after⟩
    obtain ⟨read,rfl⟩ := lookup_iff.mp got
    by_cases eq : value = .object fn
    · rw [ite_eq_left eq] at after
      cases after
      exact ⟨.inl (eq ▸ read),rfl⟩
    · rw [ite_eq_right eq] at after
      obtain ⟨next,rfl⟩ := checkAt_iff.mp after
      exact ⟨.inr ⟨⟨value,read,eq⟩,next⟩,rfl⟩
  · rintro ⟨first|⟨⟨_,skipped,ne⟩,next⟩,rfl⟩
    · refine ⟨_,_,lookup_iff.mpr ⟨first,rfl⟩,?_⟩
      rw [ite_eq_left rfl]
      exact .done
    · refine ⟨_,_,lookup_iff.mpr ⟨skipped,rfl⟩,?_⟩
      rw [ite_eq_right ne]
      exact checkAt_iff.mpr ⟨next,rfl⟩

def displayObject (i fn : ObjectId) : Code S Unit :=
  seq (unbranded i) <|
    (TemporalWorld.lookup 2 i (.symbol 1)).bind fun v =>
      seq (ensure (Conversion.Exotic.absent v)) (seq (method i fn) (tag i))

theorem object_display_iff :
    Runs sys (displayObject i fn) w () t ↔ Displayed w fn (.object i) ∧ w = t := by
  rw [displayObject,unit_step unbranded_iff,Runs.bind_iff,displayed_iff]
  constructor
  · rintro ⟨empty,value,_,got,after⟩
    obtain ⟨read,rfl⟩ := lookup_iff.mp got
    rw [test_step,unit_step method_iff,tag_iff] at after
    exact ⟨⟨empty,⟨⟨value,read,after.1⟩,after.2.1,after.2.2.1⟩⟩,after.2.2.2⟩
  · rintro ⟨⟨empty,⟨⟨_,read,missing⟩,selected,tagged⟩⟩,rfl⟩
    refine ⟨empty,_,_,lookup_iff.mpr ⟨read,rfl⟩,?_⟩
    rw [test_step,unit_step method_iff,tag_iff]
    exact ⟨missing,selected,tagged,rfl⟩

def message (fn : ObjectId) : V → Code S Unit
  | .primitive .undef => .done ()
  | .object i => displayObject i fn
  | _ => .blocked "unexpected option message"

theorem message_iff :
    Runs sys (message fn opt) w () t ↔ Displayed w fn opt ∧ w = t := by
  constructor
  · intro run
    cases opt with
    | primitive d => cases d <;> cases run; exact ⟨.undef,rfl⟩
    | object => exact object_display_iff.mp run
    | symbol => cases run
  · rintro ⟨ok,rfl⟩
    cases ok with
    | undef => exact .done
    | object slot converted => exact object_display_iff.mpr ⟨.object slot converted,rfl⟩

end JsProof.Test262.TemporalWrongComposition
