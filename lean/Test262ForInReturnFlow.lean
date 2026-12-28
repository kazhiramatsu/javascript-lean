import ObjectForInWalk
import Test262ForOfProtocol

/-!
Abrupt enumeration. Carry the last nonempty completion between
visits, propagate state through the selected body and preserve the
first noncontinuing transfer. A stopped enumeration has no closing
call in ECMA-262 §14.7.5.7, step 6.l.i.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInReturn
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open JsProof.Objects.ForIn (Step Cursor step step_iff start unpack)
open ForOf (Scalar Exit)
variable {S : Type}

abbrev Body (S : Type) := Text → Heap S → Option (Exit × Heap S)

structure Outcome (S : Type) where
  keys : List Text
  exit : Exit
  heap : Heap S

def Outcome.cons (k : Text) (r : Outcome S) : Outcome S :=
  {r with keys := k :: r.keys}

/-- The body's stop case has exactly one emitted key and no later step. -/
inductive Trace (act : Body S) (labels : List String) :
    Nat → Scalar → Heap S → Cursor → Outcome S → Prop where
  | done : Step h c .done → Trace act labels 1 prior h c ⟨[],.normal (some prior),h⟩
  | skip : Step h c (.skip next) → Trace act labels n prior h next out →
      Trace act labels (n+1) prior h c out
  | stop : Step h c (.emit k next) → act k h = some (e,t) → e.continues labels = false →
      Trace act labels 1 prior h c ⟨[k],e.fill (some prior),t⟩
  | more : Step h c (.emit k next) → act k h = some (e,t) → e.continues labels = true →
      Trace act labels n (e.carried prior) t next out →
      Trace act labels (n+1) prior h c (out.cons k)

def run (act : Body S) (labels : List String) :
    Nat → Scalar → Heap S → Cursor → Option (Outcome S)
  | 0,_,_,_ => none
  | fuel+1,prior,h,c => do
    match ← step h c with
    | .done => pure ⟨[],.normal (some prior),h⟩
    | .skip next => run act labels fuel prior h next
    | .emit k next =>
      let (e,t) ← act k h
      if e.continues labels then
        let out ← run act labels fuel (e.carried prior) t next
        pure (out.cons k)
      else pure ⟨[k],e.fill (some prior),t⟩

variable {act : Body S} {labels : List String} {h : Heap S} {c : Cursor}
  {out : Outcome S} {n fuel : Nat} {prior : Scalar}

theorem Trace.play (w : Trace act labels n prior h c out) (extra : Nat) :
    run act labels (n + extra) prior h c = some out := by
  induction w with
  | done stop =>
    rw [Nat.add_comm,run,stop.run]
    rfl
  | skip first _ ih =>
    rw [Nat.succ_add,run,first.run]
    exact ih
  | stop first body ends =>
    rw [Nat.add_comm,run,first.run]
    dsimp only [Bind.bind,Option.bind]
    rw [body]
    dsimp only
    rw [ends]
    rfl
  | more first body again _ ih =>
    rw [Nat.succ_add,run,first.run]
    dsimp only [Bind.bind,Option.bind]
    rw [body]
    dsimp only
    rw [again]
    rw [ite_eq_left (Eq.refl true),ih]
    rfl

theorem sound (ok : run act labels fuel prior h c = some out) :
    ∃ n ≤ fuel, Trace act labels n prior h c out := by
  induction fuel generalizing prior h c out with
  | zero => cases ok
  | succ fuel ih =>
    rw [run] at ok
    obtain ⟨progress,st,ok⟩ := unpack ok
    cases progress with
    | done =>
      cases ok
      exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),.done (step_iff.mp st)⟩
    | skip next =>
      obtain ⟨n,le,w⟩ := ih ok
      exact ⟨n+1,Nat.succ_le_succ le,.skip (step_iff.mp st) w⟩
    | emit k next =>
      dsimp only at ok
      obtain ⟨⟨e,t⟩,body,ok⟩ := unpack ok
      dsimp only at ok
      cases again : e.continues labels with
      | false =>
        rw [again] at ok
        cases ok
        exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),.stop (step_iff.mp st) body again⟩
      | true =>
        rw [again] at ok
        rw [ite_eq_left (Eq.refl true)] at ok
        obtain ⟨_,tail,ok⟩ := unpack ok
        cases ok
        obtain ⟨n,le,w⟩ := ih tail
        exact ⟨n+1,Nat.succ_le_succ le,.more (step_iff.mp st) body again w⟩

theorem run_iff :
    run act labels fuel prior h c = some out ↔ ∃ n ≤ fuel, Trace act labels n prior h c out := by
  constructor
  · exact sound
  · rintro ⟨m,le,w⟩
    have eq := w.play (fuel-m)
    rw [Nat.add_sub_of_le le] at eq
    exact eq

theorem Trace.deterministic {m out'} (w : Trace act labels n prior h c out)
    (other : Trace act labels m prior h c out') : out = out' := by
  have eq := w.play m
  rw [Nat.add_comm,other.play] at eq
  exact (Option.some.inj eq).symm

end JsProof.Test262.ForInReturn
