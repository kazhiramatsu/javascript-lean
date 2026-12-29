import Test262StackDataProbe

/-!
For any receiver missing its own stack key, the setter and successful propertyHelper.js probe restore exactly the initial heap. This includes identity, prototype, insertion order of every other key and the entire brand set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackData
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

def push (k : Key) (d : Descriptor) (o : Object) : Object :=
  {o with properties := (k,d)::o.properties}

theorem pushed (ne : key ≠ k) (d : Descriptor) (o : Object) (s : V) (w e c : Bool) :
    slot (push k d o) s w e c = push k d (slot o s w e c) := by
  change {o with properties := if key = k then (k,.data s w e c)::o.properties
    else (k,d)::(slot o s w e c).properties} = _
  rw [ite_eq_right ne]
  rfl

theorem dropped (ne : key ≠ k) (d : Descriptor) (o : Object) :
    (push k d o).erase key = push k d (o.erase key) := by
  change {o with properties := if key = k then (o.erase key).properties
    else (k,d)::(o.erase key).properties} = _
  rw [ite_eq_right ne]
  rfl

theorem reset (miss : o.own key = none) (v : V) :
    cleaned (slot o v true true true) v true true true = o := by
  obtain ⟨p,b,xs⟩ := o
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,d⟩ := x
    let tail : Object := ⟨p,b,xs⟩
    change (if key = k then some d else tail.own key) = none at miss
    split at miss
    next => cases miss
    next ne =>
      have rest := ih miss
      change (slot (slot (slot (push k d tail) v true true true) (trial v) true true true)
        v true true true).erase key = push k d tail
      rw [pushed ne,pushed ne,pushed ne,dropped ne]
      exact congrArg (push k d) rest

def installed (h : Store) (i : ObjectId) (o : Object) (v : Text) :=
  h.setNode i (slot o (text v) true true true)

structure Round (h : Store) (i : ObjectId) (o : Object) (v : Text) : Prop where
  missing : h.node i = some o ∧ o.own key = none
  returns : ∀ call, setStack call h home (.object i) (text v) =
      some (.normal .undef,installed h i o v)
  probe : Check (installed h i o v) i (text v) true true true h

theorem trip {h : Store} (node : h.node i = some o) (ne : home ≠ i)
    (ext : o.extensible = true) (miss : o.own key = none)
    (path : Parents h i o.prototype) (s : Text) : Round h i o s := by
  have check := probe (Heap.node_setNode node (slot o (text s) true true true))
    (o.own_put key (.data (text s) true true true)) (path.edited _)
  refine ⟨⟨node,miss⟩,fun call => StackAccess.installed ne node ext miss call s,?_⟩
  change Check _ _ _ _ _ _ ((h.setNode i (slot o (text s) true true true)).setNode i
    (cleaned (slot o (text s) true true true) (text s) true true true)) at check
  rw [overwrite,reset miss,original node] at check
  exact check

end JsProof.Test262.StackData
