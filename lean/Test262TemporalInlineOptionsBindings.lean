import Test262TemporalInlineOptionsResult
import ObjectGlobalBinding

/-!
Member tests use three top-level constants. Track the uninitialized
suffix, both receiver reads and each result read. The result identifier
is the index returned by the final allocation in that call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)
open Options (Field)
open GeneratorMeta (key str)

def Bindings (strict : Bool) (obj : Object) (i : ObjectId) (x y : Objects.Value) :=
  let g := TopLevel.Goal.script strict
  let a := key "instance"
  let b := key "result1"
  let c := key "result2"
  ∃ u v w d e f : TopLevel.Env,
    (TopLevel.Env.mk obj []).declare g a .constant = some u ∧
    u.declare g b .constant = some v ∧ v.declare g c .constant = some w ∧
    w.read g a = none ∧ w.initialize a (.object i) = some d ∧
    d.read g a = some (.object i) ∧ d.read g b = none ∧
    d.initialize b x = some e ∧ e.read g b = some x ∧
    e.read g a = some (.object i) ∧ e.read g c = none ∧
    e.initialize c y = some f ∧ f.read g c = some y ∧
    f.read g a = some (.object i) ∧ f.read g b = some x ∧ f.target = obj ∧
    ∀ z, f.assign g a z = none ∧ f.assign g b z = none ∧ f.assign g c z = none

theorem bindings (strict : Bool) (obj : Object) (i : ObjectId) (x y : Objects.Value) :
    Bindings strict obj i x y := by
  let u := (TopLevel.Env.mk obj []).push (key "instance") TopLevel.Kind.constant.initial
  let v := u.push (key "result1") TopLevel.Kind.constant.initial
  let w := v.push (key "result2") TopLevel.Kind.constant.initial
  let d := w.push (key "instance") ⟨some (.object i),false⟩
  let e := d.push (key "result1") ⟨some x,false⟩
  let f := e.push (key "result2") ⟨some y,false⟩
  exact ⟨u,v,w,d,e,f,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    fun _ => ⟨rfl,rfl,rfl⟩⟩

def value (u : World S) : Outcome → Objects.Value
  | .fresh _ => .object u.heap.nodes.length
  | .number n => .primitive (.number (.ofInt n))

theorem resultSlot {S : Type} {r : Realm} {s : Subject} {u t : World S} {v : Payload}
    (ok : ReturnedValue r s u (.fresh v) t) :
    t.internal u.heap.nodes.length = some v := by
  cases ok with
  | object made state data _ =>
    rw [World.create,ite_eq_left state.1] at made
    cases made
    exact data

end JsProof.Test262.TemporalInlineOptions
