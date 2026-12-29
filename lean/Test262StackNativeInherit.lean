import Test262StackNativeMake

/-!
An own data property shadows the accessor but does not change the slot. A plain object's parent can carry the slot without conferring one on the child. A derived constructor follows its super link and supplies its own prototype when allocating an error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackNative
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

def child (parent : ObjectId) : Object := { prototype := some parent }

structure Inherited (u t : Store) (i j : ObjectId) (f : Family) : Prop where
  fresh : place u false (child i) = (j,t)
  unmarked : isError t (.object j) = false
  sameOwner : Search t j key (depth f+1) (some ⟨home,Realm.local_.desc⟩)
  checked : ∀ r s v,
    getStack r t (.object j) = (.normal .undef,t) ∧
    Get (callbacks s) t j key (.object j) (depth f+1) (.normal .undef,t) ∧
    getStack v t (.object i) = (.normal (text (v t i)),t)
  frame : Frame t

theorem inherits (made : Made h f s i u) :
    Inherited u (place u false (child i)).2 i u.nodes.length f := by
  let t := (place u false (child i)).2
  have growth := Extends.add u false (child i)
  have keep := (growth.brand i (Heap.node_lt made.node)).trans made.marked
  have no := made.frame.live.fresh false (child i)
  have found : Search t u.nodes.length key (depth f+1) (some ⟨home,Realm.local_.desc⟩) :=
    .parent (ErrorIdentity.place_node u false (child i)) rfl rfl (keepLookup growth made.lookup)
  exact ⟨rfl,no,found,fun _ _ _ => ⟨noString no _,unbrandedGet found no _,hasString keep _⟩,
    made.frame.placed _ _⟩

def define (o : Object) (v : Text) := o.put key (.fresh (text v))

structure Shadow (u t : Store) (i : ObjectId) (v : Text) : Prop where
  applied : Objects.Properties.Applies .object u i key
    (.full (.fresh (text v))) (.normal (.object i),t)
  checked : ∀ render, Get (callbacks render) t i key (.object i) 1 (.normal (text v),t) ∧
    getStack render t (.object i) = (.normal (text (render t i)),t)
  frame : Frame t

theorem shadows (made : Made h f s i u) (ready : Frame h) (v : Text) :
    Shadow u (u.setNode i (define (object f s) v)) i v := by
  have id : i = h.nodes.length := congrArg Prod.fst made.birth.symm
  have later : start.nodes.length ≤ i := id.symm ▸ ready.size
  have ok : Objects.Properties.Applied (object f s) key (.full (.fresh (text v)))
      (define (object f s) v) := Objects.Properties.define_iff.mp rfl
  have node := Heap.node_setNode made.node (define (object f s) v)
  exact ⟨.write made.node ok,fun _ =>
    ⟨⟨_,.own node (Object.own_put _ _ _),.data⟩,hasString ((ErrorIdentity.ignores_properties
      u (.object i) i (define (object f s) v)).trans made.marked) _⟩,
    frameEdit made.frame later _⟩

theorem subConstructor (ok : Frame h) (f : Family) :
    Lineage.direct h (Target.child.ctor (.basic f)) =
      some (.normal (.object (Target.here.ctor (.basic f))),h) ∧
    Lineage.direct h (Target.child.proto (.basic f)) =
      some (.normal (.object (Target.here.proto (.basic f))),h) ∧
    Get unused h (Target.child.ctor (.basic f)) prototypeKey (.object (Target.child.ctor (.basic f)))
      1 (.normal (.object (Target.child.proto (.basic f))),h) := by
  have p : h.node (Target.child.ctor (.basic f)) =
      some (Target.child.functionObject (.basic f)) := by
    apply ok.keeps;cases f <;> rfl
  have q : h.node (Target.child.proto (.basic f)) =
      some (Target.child.prototypeObject (.basic f)) := by
    apply ok.keeps;cases f <;> rfl
  exact ⟨Lineage.direct_iff.mpr ⟨_,p,rfl⟩,Lineage.direct_iff.mpr ⟨_,q,rfl⟩,⟨_,.own p rfl,.data⟩⟩

def derived (f : Family) (s : Text) := ErrorRender.make (Target.child.proto (.basic f)) (some s)

def Subclass (h t : Store) (f : Family) (s : Text) :=
  let id := h.nodes.length
  let k := ErrorIdentity.Kind.basic f
  Lineage.direct h (Target.child.ctor k) = some (.normal (.object (Target.here.ctor k)),h) ∧
    Lineage.direct h (Target.child.proto k) = some (.normal (.object (Target.here.proto k)),h) ∧
    Get unused h (Target.child.ctor k) prototypeKey (.object (Target.child.ctor k))
      1 (.normal (.object (Target.child.proto k)),h) ∧
    place h true (derived f s) = (id,t) ∧ Frame t ∧
    ∀ r q, getStack r t (.object id) = (.normal (text (r t id)),t) ∧
      Get (callbacks q) t id key (.object id) (depth f+1) (.normal (text (q t id)),t)

theorem subclass (ok : Frame h) (f : Family) (s : Text) :
    Subclass h (place h true (derived f s)).2 f s := by
  have frame := ok.placed true (derived f s)
  have marked := ok.live.fresh true (derived f s)
  have atSub : (place h true (derived f s)).2.node (Target.child.proto (.basic f)) =
      some (Target.child.prototypeObject (.basic f)) := by
    apply frame.keeps;cases f <;> rfl
  have seek := Search.parent atSub (k := key) rfl rfl (frame.find f)
  have d : depth f-1+1 = depth f := by cases f <;> rfl
  rw [d] at seek
  have path := Search.parent (ErrorIdentity.place_node h true (derived f s)) rfl rfl seek
  obtain ⟨x,y,z⟩ := subConstructor ok f
  exact ⟨x,y,z,rfl,frame,fun _ _ => ⟨hasString marked _,brandGet path marked _⟩⟩

end JsProof.Test262.StackNative
