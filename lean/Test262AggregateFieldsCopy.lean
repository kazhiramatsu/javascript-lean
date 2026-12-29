import Test262AggregateFieldsSetup

/-!
Install a distinct empty array as the errors data property. The input array and any custom method receiver survive, and errors cannot replace message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateFields
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open Objects.Conversion (toStringKey)
open Objects.ErrorText (messageKey nameKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension Changed)
open ErrorIdentity (Target place seed Ready)


def allocatedErrors (h : Store) (m : Message) := (place (beforeCopy h m) false empty).2
def resultObject (h : Store) (m : Message) :=
  (ErrorRender.make p m.render).put errorsKey (hidden (.object (beforeCopy h m).nodes.length))
def result (h : Store) (m : Message) :=
  (allocatedErrors h m).setNode (id h m) (resultObject h m)

structure Copied (h : Store) (m : Message) : Prop where
  began : Begun h m
  defined : ErrorCause.Defined (id h m) errorsKey (.object (beforeCopy h m).nodes.length)
    (allocatedErrors h m) (.normal (),result h m)
  node : (result h m).node (id h m) = some (resultObject h m)
  input : (result h m).node h.nodes.length = some empty
  output : (result h m).node (beforeCopy h m).nodes.length = some empty
  unequal : h.nodes.length ≠ (beforeCopy h m).nodes.length
  message : (resultObject h m).own messageKey = m.render.map (fun s => hidden (text s))
  errors : (resultObject h m).own errorsKey = some (hidden (.object (beforeCopy h m).nodes.length))
  valid : Ready (result h m)
  extension : Extension (prepare h m) (result h m)

theorem copy {h : Store} (ok : Ready h) {m : Message} (good : m.good = true) : Copied h m := by
  have began := begin ok good
  have data := ErrorCause.fields m.render p .omitted
  have fresh := ErrorIdentity.place_node (beforeCopy h m) false empty
  have kept := ErrorIdentity.place_preserves false empty began.current
  have changed := ErrorCause.changed (allocatedErrors h m) (id h m) (resultObject h m)
  have ext : Extension (prepare h m) (result h m) :=
    (began.kept.trans (.add _ false empty)).edit changed
  have distinct : (beforeCopy h m).nodes.length ≠ id h m :=
    (Nat.ne_of_lt (Heap.node_lt began.current)).symm
  refine ⟨began,⟨_,kept,data.1,data.2.2.2.1,rfl⟩,Heap.node_setNode kept _,
    ext.keeps _ _ (prepared ok m).2.2.1,(changed.2.2 _ distinct).trans fresh,
    Nat.ne_of_lt (Heap.node_lt began.array),?_,Object.own_put _ _ _,
    ErrorCause.after_edit (began.stable.placed false empty) began.setup.length changed,ext⟩
  exact (Object.own_put_other _ (by decide : messageKey ≠ errorsKey) _).trans data.2.2.2.2.1

end JsProof.Test262.AggregateFields
