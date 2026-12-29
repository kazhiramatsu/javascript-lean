import Test262StackProxySetter
import Test262IntrinsicOwnMaterialize

/-!
Descriptor materialization and ToPropertyDescriptor on the recorded object. The ordinary chain ends at a root with no get or set field. Check all four properties through Get and both missing fields through HasProperty's search.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProxy
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open StackAccess (V key home start)
open JsProof.Objects.Proxies (Method Link)
open JsProof.Objects.Properties (Fields Field)

open JsProof.Objects.Proxies.Forward (ordinaryLookup)
open JsProof.Objects.Proxies.Forward.Mutations (API)

inductive Event where
  | own (owner : ObjectId) (key : Key)
  | define (owner : ObjectId) (key : Key) (descriptor : ObjectId)
  | write (owner : ObjectId) (key : Key) (v : V)
  deriving DecidableEq, Repr

abbrev History := List Event
abbrev World := Heap History

def record (h : World) (e : Event) : World := {h with extra := h.extra ++ [e]}

def inert : Calls History := fun _ _ _ h => (.throwValue (.symbol 999),h)
def hooks : Objects.Properties.Hooks History := ⟨inert,fun _ i => decide (i = StackAccess.getter ∨ i = StackAccess.setter)⟩

def bool (b : Bool) := Objects.Value.primitive (.flag b)

def bag (v : V) (w e c : Bool) : Object :=
  { prototype := some 0
    properties := [(Field.value.key,.fresh v),(Field.writable.key,.fresh (bool w)),
      (Field.enumerable.key,.fresh (bool e)),(Field.configurable.key,.fresh (bool c))] }

theorem canonical (v : V) (w e c : Bool) :
    bag v w e c = IntrinsicOwn.materialize 0 (.data v w e c) := rfl

def fromFields (d : Fields) : Option Object :=
  match d.value,d.writable,d.enumerable,d.configurable,d.getter,d.setter with
  | some v,some w,some e,some c,none,none => some (bag v w e c)
  | _,_,_,_,_,_ => none

theorem packed (v : V) : fromFields (P.desc v) = some (bag v true true true) := rfl

structure Inspection (h : World) (i : ObjectId) (v : V) : Prop where
  node : h.node i = some (bag v true true true)
  keys : (bag v true true true).ownKeys =
    [Field.value.key,Field.writable.key,Field.enumerable.key,Field.configurable.key]
  value : Get inert h i Field.value.key (.object i) 1 (.normal v,h)
  writable : Get inert h i Field.writable.key (.object i) 1 (.normal (bool true),h)
  enum : Get inert h i Field.enumerable.key (.object i) 1 (.normal (bool true),h)
  config : Get inert h i Field.configurable.key (.object i) 1 (.normal (bool true),h)
  get : Search h i Field.getter.key 2 none
  set : Search h i Field.setter.key 2 none
  fields : Objects.Properties.toDescriptor hooks h 2 (.object i) = some (.normal (P.desc v),h)

theorem inspected {h : World} (root : h.node 0 = some {})
    (node : h.node i = some (bag v true true true)) : Inspection h i v := by
  have g : Search h i Field.getter.key 2 none := .parent node rfl rfl (.missing root rfl rfl)
  have s : Search h i Field.setter.key 2 none := .parent node rfl rfl (.missing root rfl rfl)
  have a : Search h i Field.value.key 1 (some ⟨i,.fresh v⟩) := .own node rfl
  have b : Search h i Field.writable.key 1 (some ⟨i,.fresh (bool true)⟩) := .own node rfl
  have e : Search h i Field.enumerable.key 1 (some ⟨i,.fresh (bool true)⟩) := .own node rfl
  have c : Search h i Field.configurable.key 1 (some ⟨i,.fresh (bool true)⟩) := .own node rfl
  refine ⟨node,rfl,⟨_,a,.data⟩,⟨_,b,.data⟩,⟨_,e,.data⟩,⟨_,c,.data⟩,g,s,?_⟩
  have run : Objects.Properties.Converts hooks i 2 h {} Objects.Properties.order
    (.normal (P.desc v),h) :=
    .next (.read (e.mono (by decide)) .data)
      (.next (.read (c.mono (by decide)) .data)
        (.next (.read (a.mono (by decide)) .data)
          (.next (.read (b.mono (by decide)) .data)
            (.next (.skip g) (.next (.skip s) .done)))))
  exact run.run

end JsProof.Test262.StackProxy
