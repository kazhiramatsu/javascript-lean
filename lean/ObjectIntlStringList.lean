import ObjectIteratorMoves

/-!
ECMA-402 §14.5.5 StringListFromIterable. Retain the acquisition,
captured next, done and value operations from the common iterator model.
Only an item of the wrong type triggers IteratorClose. Unsupported heap
access or insufficient fuel is never interpreted as an exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.StringList
open Values (Text)
open Iteration (Record Move Moved step step_iff operations)
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

abbrev Items := List Text
def abrupt (e : Reason) : Completion Items :=
  match e with
  | .typeError => .typeError
  | .thrown x => .throwValue x

def asString : Value → Option Text
  | .primitive (.text s) => some s
  | _ => none

theorem matched {v s} (yes : asString v = some s) : v = .primitive (.text s) := by
  unfold asString at yes
  split at yes
  · cases yes; rfl
  · cases yes

variable {S : Type}
def scan (ops : Hooks S) (r : Record) :
    Nat → Items → Heap S → Option (Outcome S Items)
  | 0,_,_ => none
  | n+1,seen,h => do
    let (m,t) ← step ops true r h
    match m with
    | .exhausted => return (.normal seen,t)
    | .failed _ e => return (abrupt e,t)
    | .item v => match asString v with
      | some s => scan ops r n (seen ++ [s]) t
      | none => close ops t r.iterator .typeError

inductive Scanned (ops : Hooks S) (r : Record) :
    Items → Heap S → Nat → Outcome S Items → Prop where
  | done (move : Moved ops true r h (.exhausted,t)) :
      Scanned ops r seen h 1 (.normal seen,t)
  | failed (move : Moved ops true r h (.failed whereAt e,t)) :
      Scanned ops r seen h 1 (abrupt e,t)
  | rejected (move : Moved ops true r h (.item v,t))
      (other : asString v = none)
      (close : Closed (A:=Items) ops t r.iterator .typeError (.typeError,u)) :
      Scanned ops r seen h 1 (.typeError,u)
  | string (move : Moved ops true r h (.item (.primitive (.text s)),t))
      (tail : Scanned ops r (seen ++ [s]) t steps out) :
      Scanned ops r seen h (steps+1) out

variable {ops : Hooks S} {r : Record} {h : Heap S} {n fuel : Nat}
    {seen : Items} {out : Outcome S Items}

theorem Scanned.run (p : Scanned ops r seen h n out) (enough : n ≤ fuel) :
    scan ops r fuel seen h = some out := by
  induction p generalizing fuel with
  | done move | failed move =>
    cases fuel with
    | zero => cases enough
    | succ => rw [scan,move.run]; rfl
  | rejected move bad closed =>
    cases fuel with
    | zero => cases enough
    | succ =>
      rw [scan,move.run]
      dsimp only [bind,Option.bind]
      rw [bad]
      exact close_iff.mpr closed
  | string move _ ih =>
    cases fuel with
    | zero => cases enough
    | succ =>
      rw [scan,move.run]
      exact ih (Nat.le_of_succ_le_succ enough)

theorem scan_iff : scan ops r fuel seen h = some out ↔
    ∃ n, n ≤ fuel ∧ Scanned ops r seen h n out := by
  refine ⟨?_,fun ⟨_,enough,p⟩ => p.run enough⟩
  induction fuel generalizing seen h with
  | zero => intro impossible; cases impossible
  | succ fuel ih =>
    intro ok
    rw [scan] at ok
    obtain ⟨⟨move,t⟩,ran,next⟩ := Assign.bind_some_iff.mp ok
    have moved := step_iff.mp ran
    have one : 1 ≤ fuel+1 := Nat.succ_le_succ (Nat.zero_le _)
    cases move with
    | exhausted => cases next; exact ⟨_,one,.done moved⟩
    | failed => cases next; exact ⟨_,one,.failed moved⟩
    | item v =>
      change (match asString v with
        | some s => scan ops r fuel (seen ++ [s]) t
        | none => close ops t r.iterator .typeError) = some out at next
      split at next
      · next s good =>
          obtain ⟨n,le,p⟩ := ih next
          cases matched good
          exact ⟨_,Nat.succ_le_succ le,.string moved p⟩
      · next bad =>
          obtain ⟨got,get,rfl⟩ := close_iff.mp next
          exact ⟨_,one,.rejected moved bad ⟨got,get,rfl⟩⟩

theorem Scanned.unique {m other}
    (a : Scanned ops r seen h n out) (b : Scanned ops r seen h m other) :
    out = other :=
  Option.some.inj ((a.run (Nat.le_max_left n m)).symm.trans (b.run (Nat.le_max_right n m)))

end JsProof.Objects.Intl.StringList
