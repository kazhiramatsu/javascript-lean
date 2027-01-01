import FlowProfileAgreement

/-!
Compose commands that use the profile heap across a complete script.
The event log is threaded through every statement. A source judgment
can forget this log while retaining every other part of the heap.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Callback.Profile
open Objects.ArrayCallback (Ops Event)

abbrev Code (S A : Type) := Plan (State S) Call Reply A

def action (op : Store S → Option (A × Store S)) : Code S A :=
  .action (fun s => (op s.heap).map fun x => (x.1,{s with heap := x.2})) "unsupported operation"

def modify (op : Store S → Option (Store S)) : Code S Unit :=
  action fun h => (op h).map fun u => ((),u)

def require (test : Store S → Bool) : Code S Unit :=
  .read fun s => if test s.heap then .done () else .blocked "failed condition"

def Accounts (ops : Ops S) (h : Store S) (p : Code S A) (obs : Option (A × Store S)) : Prop :=
  ∀ (log : List Event) a t, (∃ seen, Runs (machine ops) p ⟨h,log⟩ a ⟨t,seen⟩) ↔ obs = some (a,t)

def Performs (ops : Ops S) (h : Store S) (p : Code S Unit) (obs : Option (Store S)) : Prop :=
  ∀ (log : List Event) t, (∃ seen, Runs (machine ops) p ⟨h,log⟩ () ⟨t,seen⟩) ↔ obs = some t

variable {S A B : Type} {ops : Ops S} {h u : Store S} {p : Code S A}
  {obs : Option (A × Store S)} {k : A → Code S B} {act : Code S Unit}
  {post : Option (Store S)} {a : A}

theorem Accounts.pure : Accounts ops h (.done a) (some (a,h)) := by
  intro log x t
  constructor
  · rintro ⟨seen,ran⟩; cases ran; rfl
  · intro eq; cases eq; exact ⟨_,.done⟩

theorem Accounts.blocked (message : String) : Accounts ops h (.blocked message : Code S A) none := by
  intro log x t
  constructor
  · rintro ⟨_,ran⟩; cases ran
  · intro no; cases no

theorem Accounts.action (f : Store S → Option (A × Store S)) :
    Accounts ops h (Profile.action f) (f h) := by
  intro log x t
  constructor
  · rintro ⟨seen,ran⟩
    have seen := Runs.action_iff.mp ran
    obtain ⟨⟨y,u⟩,got,eq⟩ := Objects.Assign.map_some seen
    cases eq
    exact got
  · intro got
    refine ⟨log,Runs.action_iff.mpr ?_⟩
    dsimp only
    rw [got]
    rfl

theorem Accounts.bind {ref : A → Store S → Option (B × Store S)}
    (head : Accounts ops h p obs)
    (tail : ∀ a t, Accounts ops t (k a) (ref a t)) :
    Accounts ops h (p.bind k) (obs.bind fun z => ref z.1 z.2) := by
  intro log b u
  rw [Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨seen,ran⟩
    obtain ⟨x,⟨t,l⟩,first,last⟩ := Runs.bind_iff.mp ran
    exact ⟨(x,t),(head log x t).mp ⟨l,first⟩,(tail x t l b u).mp ⟨seen,last⟩⟩
  · rintro ⟨⟨x,t⟩,initial,final⟩
    obtain ⟨l,ran⟩ := (head log x t).mpr initial
    obtain ⟨seen,rest⟩ := (tail x t l b u).mpr final
    exact ⟨seen,ran.bind rest⟩

theorem Accounts.thenDo {next : A → Code S Unit} {ref : A → Store S → Option (Store S)}
    (head : Accounts ops h p obs)
    (tail : ∀ a t, Performs ops t (next a) (ref a t)) :
    Performs ops h (p.bind next) (obs.bind fun z => ref z.1 z.2) := by
  intro log u
  rw [Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨seen,ran⟩
    obtain ⟨x,⟨t,l⟩,first,last⟩ := Runs.bind_iff.mp ran
    exact ⟨(x,t),(head log x t).mp ⟨l,first⟩,(tail x t l u).mp ⟨seen,last⟩⟩
  · rintro ⟨⟨x,t⟩,initial,final⟩
    obtain ⟨l,ran⟩ := (head log x t).mpr initial
    obtain ⟨seen,rest⟩ := (tail x t l u).mpr final
    exact ⟨seen,ran.bind rest⟩

/-- Direct formulation for a continuation written as a pattern on an
outcome pair in the source model. -/
theorem Accounts.chain {ref : A × Store S → Option (B × Store S)}
    (head : Accounts ops h p obs)
    (tail : ∀ a t, Accounts ops t (k a) (ref (a,t))) :
    Accounts ops h (p.bind k) (obs.bind ref) :=
  head.bind (ref := fun a t => ref (a,t)) tail

theorem Accounts.thenPair {next : A → Code S Unit} {ref : A × Store S → Option (Store S)}
    (head : Accounts ops h p obs)
    (tail : ∀ a t, Performs ops t (next a) (ref (a,t))) :
    Performs ops h (p.bind next) (obs.bind ref) :=
  head.thenDo (ref := fun a t => ref (a,t)) tail

theorem Performs.pure : Performs ops h (.done ()) (some h) :=
  fun log t => (Accounts.pure (a := ()) log () t).trans (by
    constructor <;> intro eq <;> cases eq <;> rfl)

theorem Performs.blocked (message : String) : Performs ops h (.blocked message) none := by
  intro log t
  constructor
  · rintro ⟨_,ran⟩; cases ran
  · intro no; cases no

theorem Performs.modify (op : Store S → Option (Store S)) :
    Performs ops h (Profile.modify op) (op h) := by
  intro log t
  rw [Profile.modify,Accounts.action _ log () t]
  cases op h with
  | none => exact ⟨fun no => (by cases no), fun no => by cases no⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

theorem Performs.require (test : Store S → Bool) :
    Performs ops h (Profile.require test) (if test h then some h else none) := by
  intro log t
  unfold Profile.require
  cases eq : test h with
  | true =>
    constructor
    · rintro ⟨seen,ran⟩
      have done := Runs.read_iff.mp ran
      rw [show test (⟨h,log⟩ : State S).heap = true from eq] at done
      cases done
      rfl
    · intro yes; cases yes
      refine ⟨log,.read ?_⟩
      rw [show test (⟨h,log⟩ : State S).heap = true from eq]
      exact .done
  | false =>
    constructor
    · rintro ⟨seen,ran⟩
      have done := Runs.read_iff.mp ran
      rw [show test (⟨h,log⟩ : State S).heap = false from eq] at done
      cases done
    · intro no; cases no

theorem Performs.thenDo {next : Code S Unit} {ref : Store S → Option (Store S)}
    (head : Performs ops h act post)
    (tail : ∀ t, Performs ops t next (ref t)) :
    Performs ops h (act.bind fun _ => next) (post.bind ref) := by
  intro log u
  rw [Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨seen,ran⟩
    obtain ⟨_,⟨t,l⟩,first,last⟩ := Runs.bind_iff.mp ran
    exact ⟨t,(head log t).mp ⟨l,first⟩,(tail t l u).mp ⟨seen,last⟩⟩
  · rintro ⟨t,initial,final⟩
    obtain ⟨l,ran⟩ := (head log t).mpr initial
    obtain ⟨seen,rest⟩ := (tail t l u).mpr final
    exact ⟨seen,ran.bind rest⟩

theorem Accounts.bounded (ops : Ops S) (h : Store S) (r : Input) (n : Nat) :
    Accounts ops h (Profile.bounded ops r n) (Objects.ArrayCallback.invoke ops h r n) := by
  intro log c t
  constructor
  · rintro ⟨seen,ran⟩
    obtain ⟨tr,hit,rfl,eq⟩ := bounded_iff.mp ran
    cases eq
    rw [Objects.ArrayCallback.invoke,hit]
    rfl
  · intro done
    obtain ⟨tr,hit,eq⟩ := Objects.Assign.map_some done
    cases eq
    exact ⟨_,bounded_iff.mpr ⟨tr,hit,rfl,rfl⟩⟩

end JsProof.Flow.Callback.Profile
