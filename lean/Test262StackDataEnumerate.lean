import Test262StackGuardOwn
import Test262ErrorCauseProbe
import ObjectForInTotal

/-!
Prove enumeration terminates on a finite prototype chain and reports precisely the own descriptor's enumerable bit. Editing the receiver cannot invalidate its ancestors. This avoids assuming a successful for-in walk.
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

inductive Parents (h : Store) (avoid : ObjectId) : Option ObjectId → Prop where
  | root : Parents h avoid none
  | more : j ≠ avoid → h.node j = some o → Parents h avoid o.prototype → Parents h avoid (some j)

theorem Parents.edited (path : Parents h i base) (o : Object) :
    Parents (h.setNode i o) i base := by
  induction path with
  | root => exact .root
  | more ne node _ ih => exact .more ne ((h.node_setNode_other ne _).trans node) ih

theorem Parents.finish (path : Parents h i base) : ∃ n, ForIn.From h base n := by
  induction path with
  | root => exact ⟨1,fun _ _ le => ForIn.stop rfl le⟩
  | more _ node _ ih =>
    obtain ⟨_,ends⟩ := ih
    exact ⟨_,ForIn.from_node node ends⟩

def Enumerated (h : Store) (i : ObjectId) (b : Bool) : Prop :=
  ∃ n xs, ForIn.run ForIn.still n h (ForIn.start i) = some (xs,h) ∧ xs.Nodup ∧
    (ascii "stack" ∈ xs ↔ b = true)

theorem enumerate {h : Store} (node : h.node i = some o) (slot : o.own key = some d)
    (path : Parents h i o.prototype) : Enumerated h i d.enumerable := by
  obtain ⟨_,parent⟩ := path.finish
  obtain ⟨xs,run⟩ := ForIn.from_node node parent [] _ (Nat.le_refl _)
  have checked := (ForIn.sound run).exact i
  exact ⟨_,xs,run,checked.2.1,(checked.2.2 _).trans (ForIn.own_visible node slot)⟩

theorem root (ready : Frame h) (ne : 0 ≠ i) : Parents h i (some 0) :=
  .more ne ready.root .root

theorem up (ready : Frame h) (ne : home ≠ i) (nonzero : 0 ≠ i) :
    Parents h i (some home) :=
  .more ne ready.original.home (root ready nonzero)

theorem ancestor (ready : Frame h) (later : start.nodes.length ≤ i)
    {j o} (request : start.node j = some o) (tail : Parents h i o.prototype) :
    Parents h i (some j) :=
  .more (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Heap.node_lt request) later))
    (ready.keeps j o request) tail

theorem rootOf (ready : Frame h) (fresh : start.nodes.length ≤ i) : Parents h i (some 0) :=
  ancestor ready fresh (o := {}) rfl .root

theorem toHome (ready : Frame h) (fresh : start.nodes.length ≤ i) : Parents h i (some home) :=
  ancestor ready fresh (StackAccess.linked .local_).home (rootOf ready fresh)

theorem basic (ready : Frame h) (fresh : start.nodes.length ≤ i) (f : Family) :
    Parents h i (some (address f)) := by
  cases f
  · exact toHome ready fresh
  all_goals exact ancestor ready fresh (initial.proto _) (toHome ready fresh)

end JsProof.Test262.StackData
