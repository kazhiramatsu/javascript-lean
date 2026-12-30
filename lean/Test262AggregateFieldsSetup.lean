import Test262AggregateFieldsArgument

/-!
Create a fresh input array per invocation. Only a method-valued message also allocates a callback and receiver. The builtin obtains the ordinary target prototype, brands the fresh instance, then converts the message with the correct receiver and argument count.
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

def argArray (h : Store) := (place h false empty).2
def addMethod (h : Store) := (place (argArray h) false ErrorCause.plain).2
def fnId (h : Store) := (argArray h).nodes.length
def receiver (h : Store) := (addMethod h).nodes.length

def prepare (h : Store) : Message → Store
  | .custom _ => (place (addMethod h) false (object (fnId h))).2
  | _ => argArray h

theorem prepared {h : Store} (ok : Ready h) (m : Message) :
    let t := prepare h m
    Ready t ∧ Extension h t ∧ t.node h.nodes.length = some empty ∧
    ∀ s, m = .custom s → t.node (receiver h) = some (object (fnId h)) := by
  have array := ErrorIdentity.place_node h false empty
  have ext := Extension.add h false empty
  have ready := ok.placed false empty
  cases m with
  | custom s =>
    let method := Extension.add (argArray h) false ErrorCause.plain
    let add := Extension.add (addMethod h) false (object (fnId h))
    exact ⟨(ready.placed _ _).placed _ _,(ext.trans method).trans add,
      (method.trans add).keeps _ _ array,fun _ _ => ErrorIdentity.place_node _ _ _⟩
  | _ => exact ⟨ready,ext,array,fun _ bad => by cases bad⟩

def value (h : Store) (m : Message) := m.raw (receiver h)
def callback (h : Store) (m : Message) := ops (receiver h) (fnId h) (m.render.getD [])
def first (h : Store) (m : Message) := (place (prepare h m) true blank).2
def id (h : Store) (m : Message) := (prepare h m).nodes.length
def beforeCopy (h : Store) (m : Message) :=
  ErrorCause.addMessage (first h m) (id h m) p m.render

theorem init_message {h : Store} {op : Strings.Ops (List ObjectId)}
    (ready : extracted v op h result) (fresh : h.node i = some blank) :
    let t := ErrorCause.addMessage h i p result
    ErrorAbrupt.initMessage op h i v = some (.normal (),t) ∧
    Changed h t i ∧ t.node i = some (ErrorRender.make p result) := by
  cases result with
  | none =>
    have eq : v = .undef := ready
    cases eq
    exact ⟨rfl,.refl _ _,fresh⟩
  | some s =>
    obtain ⟨given,converted⟩ := ready
    refine ⟨?_,ErrorCause.changed _ _ _,Heap.node_setNode fresh (ErrorCause.messageObject p s)⟩
    rw [ErrorAbrupt.initMessage,ite_eq_right given,converted]
    dsimp only [Option.bind_eq_bind,Option.bind,Outcome.bind]
    rw [fresh]
    rfl

structure Begun (h : Store) (m : Message) : Prop where
  array : (beforeCopy h m).node h.nodes.length = some empty
  setup : Ready (prepare h m)
  start : Extension h (prepare h m)
  proto : Get noGetters (prepare h m) ctor ErrorIdentity.prototypeKey (.object ctor) 1
    (.normal (.object p),prepare h m)
  absent : (prepare h m).node (id h m) = none
  marked : ErrorIdentity.isError (first h m) (.object (id h m)) = true
  converted : ErrorAbrupt.initMessage (callback h m) (first h m) (id h m) (value h m) =
    some (.normal (),beforeCopy h m)
  noCause : ErrorCause.Installed (ErrorCause.ordinary noGetters) (beforeCopy h m) (id h m)
    .undef (.normal (),beforeCopy h m)
  current : (beforeCopy h m).node (id h m) = some (ErrorRender.make p m.render)
  stable : Ready (beforeCopy h m)
  kept : Extension (prepare h m) (beforeCopy h m)

theorem begin {h : Store} (ok : Ready h) {m : Message} (good : m.good = true) :
    Begun h m := by
  obtain ⟨a,ext,array,fn⟩ := prepared ok m
  have new := a.placed true blank
  have fresh := ErrorIdentity.place_node (prepare h m) true blank
  have source := convert new good (receiver h) (fnId h)
    (fun s eq => ErrorIdentity.place_preserves _ _ (fn s eq))
  obtain ⟨got,edit,seen⟩ := init_message source fresh
  have keep := (Extension.add (prepare h m) true blank).edit edit
  exact ⟨keep.keeps _ _ array,a,ext,a.proto _ _ _,(prepare h m).allocate_fresh blank,
    a.live.fresh true blank,got,rfl,seen,ErrorCause.after_edit new a.length edit,keep⟩

end JsProof.Test262.AggregateFields
