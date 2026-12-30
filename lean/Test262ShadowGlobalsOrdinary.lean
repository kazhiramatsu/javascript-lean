import Test262ShadowGlobalsDelete
import ObjectLineage

/-!
Projection to the observed identities, ordinary prototype links and data
properties. Lexical bindings cannot alias these fixed objects. The host
chooses the default Object.prototype link with the built-in constructor
and legacy accessor, and the receiver has no shadows for either key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGlobals
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)

abbrev Realm := Heap Unit

def objectProto : Object := {
  properties := [(varKey "constructor",.data (.object 1) true false true),
    (Prototypes.legacyKey,.accessor (some 2) (some 3) false true)] }

def global (link : ObjectId) : Object := {
  prototype := some link
  properties := [(varKey "globalThis",.data (.object 4) true false true),
    (varKey "Object",.data (.object 1) true false true)] }

def initial : Realm := ⟨[objectProto,{},{},{},global 0],()⟩

def child (prototype : ObjectId) (value : Objects.Value) : Object :=
  { prototype := some prototype, properties := [(varKey "x",.fresh value)] }

/-- Only Object.prototype's actual getter and setter can occur. A missing
edge on the finite projection is a failed precondition, never used here. -/
def access : Calls Unit
  | 2,.object i,[],h => (Lineage.direct h i).getD (.typeError,h)
  | 3,.object i,[v],h => (Prototypes.legacySetter Proxies.inert h (.object i) v).getD (.typeError,h)
  | _,_,_,h => (.typeError,h)

def atReceiver (h : Realm) (key : Key) := get access h 4 key (.object 4) h.nodes.length

def assign (h : Realm) (id : ObjectId) :=
  set access h 4 Prototypes.legacyKey (.object id) (.object 4) h.nodes.length

theorem observations :
    Lineage.direct initial 4 = some (.normal (.object 0),initial) ∧
    (initial.node 4).map Object.extensible = some true ∧
    atReceiver initial (varKey "constructor") = some (.normal (.object 1),initial) ∧
    atReceiver initial (varKey "Object") = some (.normal (.object 1),initial) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def first (a : Objects.Value) : Realm :=
  ⟨[objectProto,{},{},{},global 5,child 0 a],()⟩
def second (a b : Objects.Value) : Realm :=
  ⟨[objectProto,{},{},{},global 6,child 0 a,child 0 b],()⟩
def third (a b c : Objects.Value) : Realm :=
  ⟨[objectProto,{},{},{},global 6,child 0 a,child 7 b,child 0 c],()⟩

/-- The assignment is caught only if it throws. Reflect.set succeeds
through the first child, so the right-hand side of && runs and mutates
the second child, not globalThis. All object identities remain distinct. -/
def Writes (a b c : Objects.Value) :=
  assign (initial.allocate (child 0 a)).2 5 = some (.normal true,first a) ∧
  atReceiver (first a) (varKey "x") = some (.normal a,first a) ∧
  assign ((first a).allocate (child 0 b)).2 6 = some (.normal true,second a b) ∧
  atReceiver (second a b) Prototypes.legacyKey = some (.normal (.object 6),second a b) ∧
  Prototypes.reflect Proxies.inert ((second a b).allocate (child 0 c)).2
    (.object 6) (.object 7) = some (.normal true,third a b c) ∧
  atReceiver (third a b c) (varKey "x") = some (.normal b,third a b c) ∧
  Lineage.direct (third a b c) 6 = some (.normal (.object 7),third a b c)

theorem writes (a b c : Objects.Value) : Writes a b c :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ShadowGlobals
