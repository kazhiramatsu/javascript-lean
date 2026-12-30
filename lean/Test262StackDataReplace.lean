import Test262StackDataCycle

/-!
The descriptor supplied to defineProperty, any later call to preventExtensions, the abrupt/normal branch of the intrinsic and the post-call descriptor are all distinct checks. An instance with a read-only stack and preventExtensions need not be frozen as a whole.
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

structure Spec where
  v : Text
  write : Bool
  enum : Bool
  config : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def Spec.fresh (v : Text) : Spec := ⟨v,true,true,true⟩

def Spec.replaced (d : Spec) (newValue : Text) : Spec :=
  if d.write then {d with v := newValue} else d

def Spec.slot (d : Spec) := Descriptor.data (text d.v) d.write d.enum d.config

def Spec.Observe (d : Spec) (h : Store) (i : ObjectId) (t : Store) :=
  Check h i (text d.v) d.write d.enum d.config t

def Spec.attempt (d : Spec) : Objects.Completion V :=
  if d.write then .normal .undef else .typeError

def Spec.after (d : Spec) (o : Object) (v : Text) : Object :=
  if d.write then o.put key (d.replaced v).slot else o

theorem replaced {h : Store} (node : h.node i = some o) (ne : home ≠ i)
    (d : Spec) (seen : o.own key = some d.slot) (v : Text) (call : Hooks) :
    setStack call h home (.object i) (text v) =
      some (d.attempt,h.setNode i (d.after o v)) ∧
    (d.after o v).own key = some (d.replaced v).slot ∧
    (d.after o v).prototype = o.prototype := by
  obtain ⟨x,w,e,c⟩ := d
  have here := StackGuard.lookupOne node seen
  cases w with
  | false =>
    have no := Iteration.Setter.strict_failure (v := text v) (call := call)
      ne node seen ⟨_,here,.readonly⟩
    refine ⟨?_,seen,rfl⟩
    change _ = some (Objects.Completion.typeError (A:=V),h.setNode i o)
    rw [original node]
    exact no
  | true =>
    have out : Set call h i key (text v) (.object i) h.nodes.length
        (.normal true,h.setNode i (slot o (text v) true e c)) :=
      ⟨_,here,.data (.replace node seen)⟩
    exact ⟨(StackAccess.child ne node).mpr (.existing seen out),Object.own_put _ _ _,rfl⟩

def prevent (close : Bool) (o : Object) : Object := if close then Integrity.close o else o

def Prevented (lock : Bool) (h : Store) (i : ObjectId) (t : Store) :=
  if lock then Integrity.Mutation.run Integrity.ordinary h i .prevent = some (.normal (.object i),t)
  else h = t

theorem prepare {h : Store} (node : h.node i = some o) (lock : Bool)
    (seen : o.own key = some d) :
    Prevented lock h i (h.setNode i (prevent lock o)) ∧
    (prevent lock o).own key = some d ∧ (prevent lock o).prototype = o.prototype := by
  cases lock with
  | false => exact ⟨(original node).symm,seen,rfl⟩
  | true =>
    have start : Integrity.ordinary.prevent h i =
        some (.normal true,h.setNode i (Integrity.close o)) := by
      dsimp only [Integrity.ordinary]; rw [node]; rfl
    refine ⟨?_,seen,rfl⟩
    change Integrity.Mutation.run _ _ _ .prevent = _
    rw [Integrity.Mutation.run,start]; rfl

inductive Existing (f : Family) (s : Text) (d : Spec) (lock : Bool) (v : Text) (h : Store) :
    Store → Prop where
  | done : Made h f s i a → StackGuard.P.Own a i d.slot b → Prevented lock b i c →
      (∀ call, setStack call c home (.object i) (text v) = some (d.attempt,u)) →
      (d.replaced v).Observe u i t → isError t (.object i) = true →
      Existing f s d lock v h t

theorem existing (ready : Frame h) (f : Family) (s : Text) (d : Spec) (lock : Bool) (v : Text) :
    ∃ t, Existing f s d lock v h t ∧ Frame t := by
  have made := make ready f s
  have created := StackGuard.P.create made.frame ready.size made.node rfl rfl d.slot
  let b := (object f s).put key d.slot
  have second := Heap.node_setNode made.node b
  obtain ⟨setup,slotC,protoC⟩ := prepare second lock (Object.own_put _ _ _)
  have c := Heap.node_setNode second (prevent lock b)
  have okC := frameEdit created.frame ready.size (prevent lock b)
  have outcome := replaced c (distinct_home ready.size) d slotC v
  let out := d.after (prevent lock b) v
  have u := Heap.node_setNode c out
  have okU := frameEdit okC ready.size out
  have verified := probe u (outcome unused).2.1 (by
    unfold out
    rw [(outcome unused).2.2,protoC]
    exact basic okU ready.size f)
  exact ⟨_,.done made created setup (fun call => (outcome call).1) verified made.marked,
    frameEdit okU ready.size _⟩

end JsProof.Test262.StackData
