import Test262AggregateFieldsCopy

/-!
Link the read-only check and the destructive propertyHelper probe to descriptor contents. Run any finite sequence in the same heap. Prove both directions by induction.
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


structure Expected where
  value : Text
  flags : ErrorCause.Attributes
  deriving Repr, Lean.ToExpr

structure Test where
  msg : Message
  expectation : Option Expected
  deriving Repr, Lean.ToExpr

def equalField (x : Option Expected) (actual : Option Text) : Bool :=
  match x,actual with
  | none,none => true
  | some e,some s => decide (s = e.value) && e.flags.valid
  | _,_ => false

def Test.approved (x : Test) := x.msg.good && equalField x.expectation x.msg.render
def Test.observed (x : Test) (h t : Store) : Prop :=
  let o := resultObject h x.msg
  match x.expectation with
  | none => t = result h x.msg ∧ o.own messageKey = none
  | some e =>
    e.flags.matches ∧ o.own messageKey = some (hidden (text e.value)) ∧
    ErrorCause.Probe noGetters (result h x.msg) (id h x.msg) (ascii "message") (text e.value) t

structure Ran (h : Store) (x : Test) (t : Store) : Prop where
  allowed : x.msg.good = true
  built : Copied h x.msg
  observed : x.observed h t
  unchanged : Changed (result h x.msg) t (id h x.msg)

theorem build {h : Store} (ok : Ready h) {x : Test} (yes : x.approved = true) :
    ∃ t, Ran h x t ∧ Ready t ∧ Extension h t := by
  obtain ⟨m,e⟩ := x
  change (m.good && equalField e m.render) = true at yes
  obtain ⟨good,eq⟩ := Bool.and_eq_true _ _ |>.mp yes
  have done := copy ok good
  have witness : ∃ t, (Test.mk m e).observed h t ∧ Changed (result h m) t (id h m) := by
    have value := done.message
    cases e with
    | none =>
      cases seen : m.render <;> rw [seen] at eq value
      · exact ⟨_,⟨rfl,value⟩,.refl _ _⟩
      · cases eq
    | some a =>
      cases seen : m.render <;> rw [seen] at eq value
      · cases eq
      next s =>
        rw [equalField,Bool.and_eq_true,decide_eq_true_eq,ErrorCause.matches_iff] at eq
        rw [eq.1] at value
        obtain ⟨t,test,frame⟩ := ErrorCause.probe_at (s:=ascii "message") (v:=text a.value)
          _ done.node value
        exact ⟨t,⟨eq.2,value,test⟩,frame⟩
  obtain ⟨t,obs,frame⟩ := witness
  exact ⟨t,⟨good,done,obs,frame⟩,ErrorCause.after_edit done.valid done.began.setup.length frame,
    done.began.start.trans (done.extension.edit frame)⟩

theorem checked {h t : Store} {x : Test} (run : Ran h x t) : x.approved = true := by
  obtain ⟨m,e⟩ := x
  obtain ⟨good,done,obs,_⟩ := run
  refine (Bool.and_eq_true _ _).mpr ⟨good,?_⟩
  have value := done.message
  change equalField e m.render = true
  cases e with
  | none =>
    have absent : (resultObject h m).own messageKey = none := obs.2
    cases seen : m.render
    · rfl
    · rw [absent,seen] at value; cases value
  | some a =>
    have attr : a.flags.matches := obs.1
    have present : (resultObject h m).own messageKey = some (hidden (text a.value)) := obs.2.1
    cases seen : m.render <;> rw [present,seen] at value
    · cases value
    next s =>
      have inner : hidden (text a.value) = hidden (text s) := Option.some.inj value
      have eq := (Descriptor.data.inj inner).1
      cases eq
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true rfl,ErrorCause.matches_iff.mpr attr⟩

theorem Ran.ext {h t : Store} {x : Test} (run : Ran h x t) : Extension h t :=
  run.built.began.start.trans (run.built.extension.edit run.unchanged)

inductive Sequence : Store → List Test → Store → Prop where
  | nil : Sequence h [] h
  | cons : Ran h x u → Sequence u xs t → Sequence h (x::xs) t

theorem Sequence.ext {h t : Store} {xs : List Test} (r : Sequence h xs t) : Extension h t := by
  induction r with
  | nil => exact .refl _
  | cons x _ ih => exact x.ext.trans ih

theorem accepted_iff {h : Store} (ok : Ready h) (xs : List Test) :
    xs.all Test.approved = true ↔ ∃ t, Sequence h xs t ∧ Ready t ∧ Extension h t := by
  induction xs generalizing h with
  | nil => exact ⟨fun _ => ⟨_,.nil,ok,.refl _⟩,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨u,first,start,ext⟩ := build ok a
      obtain ⟨t,rest,last,ext2⟩ := (ih start).mp b
      exact ⟨t,.cons first rest,last,ext.trans ext2⟩
    · rintro ⟨t,both,last,_⟩
      cases both with
      | cons first rest =>
        have ready := ErrorCause.after_edit first.built.valid first.built.began.setup.length first.unchanged
        exact ⟨checked first,(ih ready).mpr ⟨t,rest,last,rest.ext⟩⟩

end JsProof.Test262.AggregateFields
