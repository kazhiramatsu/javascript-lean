import Test262AsyncTicksRead
import Test262PromiseFrame
import Test262AsyncSyntax

/-!
ECMA-262 (16th edition), §§27.1.6.4, 27.2.4.7.1, 27.7.5.3.
Only the intrinsic Promise constructor is used. A getter on the payload
may throw. An inherited getter logs an observation and returns Promise.
Plain iterator results and undefined are non-thenable.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks
open Values (Text)
open Async (Outcome)

inductive Getter where
  | intrinsic
  | inherited (label : Text)
  | throws
  deriving DecidableEq

inductive Site where
  | payload
  | result

def Hook.getter : Hook → Site → Getter
  | .inherited label,_ => .inherited label
  | .ownThrow _,.payload => .throws
  | .ownThrow _,.result => .intrinsic

inductive Observation where
  | before
  | lookup (site : Site) (getter : Getter)
  | close
  | unwrap (done : Bool)
  | body
  | finished
  | rejected
  | caught

def Observation.text (p : Program) : Observation → Option Text
  | .before => some p.before
  | .lookup _ (.inherited label) => some label
  | .body => p.during
  | .finished => some p.after
  | .caught => match p.hook with | .ownThrow label => some label | _ => none
  | _ => none

inductive Subject where
  | ordinary (v : Async.Value)
  | promise (site : Site) (id : Nat)

inductive Resolution where
  | reused (id : Nat)
  | fresh (id : Nat) (v : Async.Value)
  | abrupt

def resolve (hook : Hook) (fresh : Nat) : Subject → List Observation × Resolution
  | .ordinary v => ([],.fresh fresh v)
  | .promise site id =>
    let getter := hook.getter site
    ([.lookup site getter],if getter = .throws then .abrupt else .reused id)

theorem ordinary (hook : Hook) (id : Nat) (v : Async.Value) :
    resolve hook id (.ordinary v) = ([],.fresh id v) := rfl

theorem inherited (fresh id : Nat) (site : Site) (label : Text) :
    resolve (.inherited label) fresh (.promise site id) =
      ([.lookup site (.inherited label)],.reused id) := rfl

theorem own_lookup (fresh id : Nat) (label : Text) :
    resolve (.ownThrow label) fresh (.promise .payload id) =
      ([.lookup .payload .throws],.abrupt) ∧
    resolve (.ownThrow label) fresh (.promise .result id) =
      ([.lookup .result .intrinsic],.reused id) := ⟨rfl,rfl⟩

theorem lookup_iff {hook : Hook} {fresh : Nat} {subject : Subject} :
    (resolve hook fresh subject).1 ≠ [] ↔ ∃ site id, subject = .promise site id := by
  cases subject with
  | ordinary =>
    constructor
    · exact fun h => False.elim (h rfl)
    · rintro ⟨_,_,h⟩; cases h
  | promise site id =>
    exact ⟨fun _ => ⟨site,id,rfl⟩,fun _ h => nomatch h⟩

theorem abrupt_iff {hook : Hook} {fresh : Nat} {subject : Subject} :
    (resolve hook fresh subject).2 = .abrupt ↔
      ∃ label id, hook = .ownThrow label ∧ subject = .promise .payload id := by
  constructor
  · intro h
    cases subject with
    | ordinary => cases h
    | promise site id =>
      cases hook with
      | inherited => cases h
      | ownThrow label => cases site <;> first | exact ⟨label,id,rfl,rfl⟩ | cases h
  · rintro ⟨_,_,rfl,rfl⟩; rfl

inductive Tag where
  | tick (text : Text) (child : Nat)
  | compare (child : Nat)
  | done (child : Nat)
  | unwrap (adapter : Nat) (done : Bool)
  | resume (id : Nat) (done : Bool)
  | caught (child : Nat)

abbrev Job := Async.Job Tag
abbrev Tasks := Async.State Tag

inductive Op where
  | alloc
  | settle (id : Nat) (outcome : Outcome)
  | on (id : Nat) (tag : Tag)

def Op.apply (s : Tasks) : Op → Option Tasks
  | .alloc => some s.alloc
  | .settle i r => s.settle i r
  | .on i k => s.subscribe i k

def issue (s : Tasks) : List Op → Option Tasks
  | [] => some s
  | op :: ops => do issue (← op.apply s) ops

theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a,rfl,h⟩

theorem issued {s t : Tasks} {ops} (h : issue s ops = some t) : Async.Local s t := by
  induction ops generalizing s with
  | nil => cases h; exact Async.Local.refl _
  | cons op ops ih =>
    rw [issue] at h
    obtain ⟨u,action,rest⟩ := bind_some h
    have step : Async.Local s u := by
      cases op with
      | alloc => cases action; exact Async.Local.alloc _
      | settle => exact Async.Local.settle action
      | on => exact Async.Local.subscribe action
    exact step.trans (ih rest)

end JsProof.Test262.AsyncTicks
