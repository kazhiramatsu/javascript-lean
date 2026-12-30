import Test262StackDataCycle
import Test262StackGetterRealm

/-!
Realm attribution for the setter. Materialize each new TypeError in its originating realm, forward the foreign thrown object unchanged and inspect thrown.constructor as assert.throws does. The second attempt uses the first catch's heap. Messages and traces are unobserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackBorrow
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

open StackAccess (setStack)

open StackGuard (Hooks distinct_home)
open ErrorCause (trial distinct)

open StackData (Parents Round trip)
open StackGetter (foreign plainB errorB otherB bCtor foreignStable)

def typeCtor (a : Realm) := a.whereFrom.ctor (.basic .typeError)
def typeProto (a : Realm) := a.whereFrom.proto (.basic .typeError)
def fault (a : Realm) : Object := {prototype := some (typeProto a)}

def convert (a : Realm) (o : Outcome (List ObjectId) V) : Outcome (List ObjectId) V :=
  match o with
  | (.typeError,t) => (.throwValue (.object t.nodes.length),(place t true (fault a)).2)
  | out => out

def borrow (a : Realm) (next : Hooks) (h : Store) (self : V) (s : Text) :=
  (setStack next h a.home self (text s)).map (convert a)

def dispatch : Hooks := fun id self args h =>
  if id = Realm.foreign.fn .set then
    convert .foreign ((setStack unused h Realm.foreign.home self (args.headD .undef)).getD
      (.throwValue (.symbol 999),h))
  else unused id self args h

def caught (a : Realm) (h : Store) (i : ObjectId) :=
  Get unused h i ErrorIdentity.constructorKey (.object i) 2 (.normal (.object (typeCtor a)),h)

theorem distinctCtor : typeCtor .local_ ≠ typeCtor .foreign := by decide

theorem caughtIn (ready : Frame h) (a : Realm) :
    let i := h.nodes.length
    let t := (place h true (fault a)).2
    Frame t ∧ isError t (.object i) = true ∧ caught a t i := by
  have after := ready.placed true (fault a)
  refine ⟨after,ready.live.fresh _ _,?_⟩
  have p : (place h true (fault a)).2.node (typeProto a) =
      some (a.whereFrom.prototypeObject (.basic .typeError)) := by
    apply after.keeps; cases a <;> rfl
  exact ⟨_,.parent (ErrorIdentity.place_node _ _ _) rfl rfl (.own p rfl),.data⟩

theorem rejectedElsewhere {a b : Realm} (ne : typeCtor a ≠ typeCtor b) (actual : caught a h i) :
    ¬caught b h i := by
  intro wrong
  have eq := Option.some.inj ((get_iff.mp actual).symm.trans (get_iff.mp wrong))
  exact ne (by injection eq with e; injection e with v; injection v)

def Errors (a : Realm) (h : Store) (self : ObjectId) (v : Text) (t : Store) :=
  borrow .local_ dispatch h (.object self) v = some (.throwValue (.object h.nodes.length),t) ∧
  isError t (.object h.nodes.length) = true ∧ caught a t h.nodes.length ∧
  (∀ b, typeCtor a ≠ typeCtor b → ¬caught b t h.nodes.length) ∧ Frame t

theorem localError (ready : Frame h) (v : Text) :
    Errors .local_ h home v (place h true (fault .local_)).2 := by
  obtain ⟨frame,marked,observed⟩ := caughtIn ready .local_
  refine ⟨?_,marked,observed,fun _ ne => rejectedElsewhere ne observed,frame⟩
  unfold borrow home
  rw [StackAccess.refuses_home]
  rfl

theorem asForeign (h : Store) (v : Text) :
    dispatch (Realm.foreign.fn .set) (.object Realm.foreign.home) [text v] h =
      (.throwValue (.object h.nodes.length),(place h true (fault .foreign)).2) := by
  change convert .foreign ((setStack unused h Realm.foreign.home (.object Realm.foreign.home)
    (text v)).getD (.throwValue (.symbol 999),h)) = _
  rw [StackAccess.refuses_home]
  rfl

theorem foreignError (ready : Frame h) (v : Text) :
    Errors .foreign h Realm.foreign.home v (place h true (fault .foreign)).2 := by
  have linked := foreignStable ready
  have forwarded := StackGuard.forwardedThrow linked.home linked.own StackAccess.distinct.1
    dispatch v (asForeign h v)
  obtain ⟨frame,marked,observed⟩ := caughtIn ready .foreign
  refine ⟨?_,marked,observed,fun _ ne => rejectedElsewhere ne observed,frame⟩
  unfold borrow
  unfold home at forwarded
  rw [forwarded]
  rfl

theorem foreignPath (ready : Frame h) (fresh : start.nodes.length ≤ i) :
    Parents h i (some Target.other.objectRoot) :=
  StackData.ancestor ready fresh (j:=2) (o:={}) rfl .root

structure Across (s a b x y : Text) : Prop where
  different : home ≠ Realm.foreign.home ∧ setter ≠ Realm.foreign.fn .set
  lookup : Get unused start bCtor prototypeKey (.object bCtor) 1
    (.normal (.object Realm.foreign.home),start)
  brand : isError (errorB s) (.object start.nodes.length) = true
  instanceSlot : Round (errorB s) start.nodes.length (foreign s) a
  blank : Round (otherB s) (errorB s).nodes.length plainB b
  linked : StackAccess.Linked .foreign (otherB s) ∧ StackAccess.roleTag.callable = true
  reports : ∃ u t, Errors .foreign (otherB s) Realm.foreign.home x u ∧ Errors .local_ u home y t

theorem across (s a b x y : Text) : Across s a b x y := by
  have made := initial.placed true (foreign s)
  have later := made.placed false plainB
  have path := StackData.ancestor made initial.size (StackAccess.linked .foreign).home
    (foreignPath made initial.size)
  have plain := foreignPath later made.size
  have first := foreignError later x
  exact ⟨⟨StackAccess.distinct.1,StackAccess.distinct.2.2.1⟩,StackGetter.ctor,
    initial.live.fresh true (foreign s),
    trip (ErrorIdentity.place_node _ _ _) (distinct_home initial.size) rfl rfl path a,
    trip (ErrorIdentity.place_node _ _ _) (distinct_home made.size) rfl rfl plain b,
    ⟨foreignStable later,rfl⟩,_,_,first,localError first.2.2.2.2 y⟩

end JsProof.Test262.StackBorrow
