import Test262StackGuardProtect
import ObjectDefineProperty

/-!
An own stack property is created with DefineProperty. For an existing accessor preserve the call's receiver, sole argument, writes and even a thrown value. A missing setter fails without reading the getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGuard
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

abbrev Hooks := Calls (List ObjectId)
namespace P
open JsProof.Objects.Properties

structure Own (h : Store) (i : ObjectId) (d : Descriptor) (t : Store) : Prop where
  applied : Applies .object h i key (.full d) (.normal (.object i),t)
  node : ∃ o, t.node i = some o ∧ o.own key = some d
  frame : Frame t

theorem create (ready : Frame h) (fresh : start.nodes.length ≤ i) (seen : h.node i = some o)
    (ext : o.extensible = true) (miss : o.own key = none) (d : Descriptor) :
    Own h i d (h.setNode i (o.put key d)) := by
  have ok : Applied o key (.full d) (o.put key d) := by
    apply define_iff.mp
    apply (create_iff miss).mpr
    cases d <;> exact ⟨rfl,ext,rfl⟩
  exact ⟨.write seen ok,⟨_,Heap.node_setNode seen _,o.own_put key d⟩,frameEdit ready fresh _⟩

end P

theorem lookupOne {h : Store} (node : h.node i = some o) (slot : o.own key = some d) :
    Search h i key h.nodes.length (some ⟨i,d⟩) := by
  have lt := Heap.node_lt node
  cases eq : h.nodes.length with
  | zero => rw [eq] at lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n => exact .own node slot

theorem invoke {h : Store} (node : h.node i = some o)
    (slot : o.own key = some (.accessor g (some setterId) enum cfg)) (ne : home ≠ i)
    (call : Hooks) (s : Text) :
    setStack call h home (.object i) (text s) =
      some (strictResult .undef (Outcome.map (fun _ => true) (call setterId (.object i) [text s] h))) :=
  (StackAccess.child ne node).mpr (.existing slot ⟨_,lookupOne node slot,.setter⟩)

theorem missing {h : Store} (node : h.node i = some o)
    (slot : o.own key = some (.accessor g none enum cfg)) (ne : home ≠ i)
    (call : Hooks) (s : Text) :
    setStack call h home (.object i) (text s) = some (.typeError,h) :=
  Iteration.Setter.strict_failure ne node slot ⟨_,lookupOne node slot,.missing⟩

theorem forwardedThrow {h : Store} (node : h.node i = some o)
    (slot : o.own key = some (.accessor g (some setterId) enum cfg)) (ne : home ≠ i)
    (call : Hooks) (s : Text) (fault : call setterId (.object i) [text s] h = (.throwValue e,t)) :
    setStack call h home (.object i) (text s) = some (.throwValue e,t) := by
  rw [invoke node slot ne,fault]; rfl

end JsProof.Test262.StackGuard
