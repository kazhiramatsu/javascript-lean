import Test262StackNativeFrame
import Test262StackAccessObserve

/-!
The two getters come from different prototypes. Both inspect the shared heap's receiver slot directly. The realm of the constructor selects the instance prototype, while the borrowed getter's realm makes no difference to the brand check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGetter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

def foreign (s : Text) : Object := ErrorRender.make Realm.foreign.home (some s)
def plainB : Object := {prototype := some Target.other.objectRoot}
def errorB (s : Text) := (place start true (foreign s)).2
def otherB (s : Text) := (place (errorB s) false plainB).2
def localA (s t : Text) := (place (otherB s) true (object .error t)).2

def call (a : Realm) (r : Render) (h : Store) (v : V) := callbacks r (a.fn .get) v [] h

theorem apply (a : Realm) (r : Render) (h : Store) (v : V) :
    call a r h v = getStack r h v := by cases a <;> rfl

def bCtor := Target.other.ctor (.basic .error)

theorem ctor :
    Get unused start bCtor prototypeKey (.object bCtor) 1
      (.normal (.object Realm.foreign.home),start) :=
  get_iff.mpr rfl

theorem foreignStable (ready : Frame h) : StackAccess.Linked .foreign h :=
  ⟨ready.keeps _ _ rfl,rfl,ready.keeps _ _ rfl,ready.keeps _ _ rfl,ready.old _ (by decide)⟩

structure Across (s t : Text) : Prop where
  different : home ≠ Realm.foreign.home ∧ getter ≠ Realm.foreign.fn .get
  lookup : Get unused start bCtor prototypeKey (.object bCtor) 1
    (.normal (.object Realm.foreign.home),start)
  foreignObject : (errorB s).node start.nodes.length = some (foreign s)
  checkedB : ∀ r, call .local_ r (errorB s) (.object start.nodes.length) =
    (.normal (text (r (errorB s) start.nodes.length)),errorB s)
  blank : (otherB s).node (errorB s).nodes.length = some plainB
  checkedPlain : ∀ r, call .local_ r (otherB s) (.object (errorB s).nodes.length) =
    (.normal .undef,otherB s)
  checkedPrototype : ∀ r, call .local_ r (otherB s) (.object Realm.foreign.home) =
    (.normal .undef,otherB s)
  getterB : StackAccess.Linked .foreign (otherB s) ∧ StackAccess.roleTag.callable = true
  builtA : Made (otherB s) .error t (otherB s).nodes.length (localA s t)
  checkedA : ∀ r, call .foreign r (localA s t) (.object (otherB s).nodes.length) =
    (.normal (text (r (localA s t) (otherB s).nodes.length)),localA s t)

theorem across (s t : Text) : Across s t := by
  have ok := initial.placed true (foreign s)
  have done := ok.placed false plainB
  have last := make done .error t
  refine ⟨⟨StackAccess.distinct.1,StackAccess.distinct.2.1⟩,ctor,ErrorIdentity.place_node _ _ _,
    fun _ => hasString (initial.live.fresh true (foreign s)) _,
    ErrorIdentity.place_node _ _ _,fun r => noString (ok.live.fresh false plainB) r,
    fun r => noString (foreignStable done).unmarked r,⟨foreignStable done,rfl⟩,
    last,fun _ => hasString last.marked _⟩

end JsProof.Test262.StackGetter
