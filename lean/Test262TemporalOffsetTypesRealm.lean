import Test262TemporalOffsetTypesCase

/-!
The witness has a genuine Object.prototype.toString data property.
Date fields and option keys absent on an object remain absent along
the prototype chain, independently of this inherited method.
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

structure Home (r : Realm) (te : TypeErrorInfo) (fn : ObjectId) (b : Entry) (w : World S) : Prop where
  global : Global r te b.site w
  callable : r.calls r.ctor = true
  clean : TemporalTypes.Clean r w
  options : TemporalPrecision.Pristine r fn w
  printable : ∃ printer, TemporalWrong.Printable w r printer

theorem Home.keep (h : Home r te fn b w) (ext : w.extendsHeap t) : Home r te fn b t := by
  obtain ⟨i,show_⟩ := h.printable
  exact ⟨h.global.preserved ext,h.callable,h.clean.preserved ext,h.options.more ext,
    i,show_.later ext⟩

def action (m : Method) : Action :=
  ⟨m,match m with
     | .compare => []
     | .round => ascii "years"
     | .total => ascii "days",.string⟩

theorem Home.relative (h : Home r te fn (.relative m) w) :
    TemporalRelativeReject.Home r fn (action m) w :=
  ⟨h.global.site,h.options,h.clean,h.callable⟩

theorem possible (b : Entry) :
    ∃ r te fn, ∃ w : World Unit, Home r te fn b w := by
  let s := b.site
  let base := TemporalWrong.Example.world s .zonedDateTime
  let r := TemporalWrong.Example.realm s
  have fields : TemporalTypes.Clean r base :=
    ⟨TemporalWrong.Example.ordinary,rfl,rfl,TemporalWrong.Example.clean⟩
  have choices : TemporalOptions.Clean r base :=
    ⟨TemporalWrong.Example.ordinary,rfl,rfl,by intro field;cases field <;> rfl⟩
  obtain ⟨_,node,_,ext⟩ := World.push_state base {prototype := some r.objectProto} none
  exact ⟨r,TemporalWrong.Example.err,base.heap.nodes.length,_,
    ⟨(TemporalWrong.Example.global s .zonedDateTime).preserved ext,rfl,fields.preserved ext,
      ⟨choices.preserved ext,_,node,rfl,fun _ => rfl⟩,
      13,(TemporalWrong.Example.printable s .zonedDateTime).later ext⟩⟩

end JsProof.Test262.TemporalOffsetTypes
