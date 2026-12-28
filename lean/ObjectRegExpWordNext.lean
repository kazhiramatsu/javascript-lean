import ObjectRegExpWord
import ObjectStringRegExpNext

/-! RegExp String iteration for a single word escape and flags g or
empty. Each builtin success consumes one unit. In a non-global search
the suspended generator returns at the next request without retrying.
Writeback is an explicit part of the transition. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.WordPattern
open Values (Text Number)
open RegExpIteration (Match Item observed)
open ArraySearch (limit toLength truncate)

inductive Cursor where
  | ready (start : Nat)
  | afterSingle
  | completed
  deriving Repr, Lean.ToExpr, DecidableEq

structure Reply where
  item : Item
  after : Cursor
  write : Option Number
  deriving Repr, Lean.ToExpr, DecidableEq

def Cursor.lastIndex : Cursor → Number
  | .ready n => .ofNat n
  | .afterSingle | .completed => .posZero

def Cursor.valid (g : Bool) (s : Text) : Cursor → Prop
  | .ready n => n ≤ s.length ∧ (g = false → n = 0)
  | .afterSingle => g = false
  | .completed => True

def single (s : Text) (i u : Nat) := observed s [u] i
def done : Reply := ⟨.undefined,.completed,none⟩
def miss (g : Bool) : Reply := ⟨.undefined,.completed,if g then some .posZero else none⟩
def hit (g : Bool) (s : Text) (i u : Nat) : Reply :=
  if g then ⟨.result (single s i u),.ready (i+1),some (.ofNat (i+1))⟩
  else ⟨.result (single s i u),.afterSingle,none⟩

def resume (g : Bool) (s : Text) : Cursor → Reply
  | .afterSingle | .completed => done
  | .ready n =>
    let start := if g then toLength (truncate (.ofNat n)) else 0
    match scan start s with
    | none => miss g
    | some (i,u) => hit g s i u

inductive Step (g : Bool) (s : Text) : Cursor → Reply → Prop where
  | completed : Step g s .completed done
  | finished : Step g s .afterSingle done
  | absent : Missing s n → Step g s (.ready n) (miss g)
  | present : First s n i u → Step g s (.ready n) (hit g s i u)

variable {c : Cursor} {s : Text} {g : Bool} {r : Reply}

theorem initial (g : Bool) (s : Text) : Cursor.valid g s (.ready 0) :=
  ⟨Nat.zero_le _,fun _ => rfl⟩

theorem resumed (small : s.length ≤ limit) (valid : Cursor.valid g s (.ready n)) :
    resume g s (.ready n) =
      match scan n s with | none => miss g | some (i,u) => hit g s i u := by
  have length := ArraySearch.length_nat (Nat.le_trans valid.1 small)
  have fromIndex : (if g then toLength (truncate (.ofNat n)) else 0) = n := by
    cases g with
    | true => exact length
    | false => exact (valid.2 rfl).symm
  rw [resume,fromIndex]

theorem resume_iff (small : s.length ≤ limit) (valid : c.valid g s) :
    resume g s c = r ↔ Step g s c r := by
  constructor
  · rintro rfl
    cases c with
    | afterSingle => exact .finished
    | completed => exact .completed
    | ready n =>
      rw [resumed small valid]
      cases chosen : scan n s with
      | none => exact .absent (missing_iff.mp chosen)
      | some p => cases p;exact .present (scan_iff.mp chosen)
  · intro step
    cases step with
    | completed | finished => rfl
    | absent no => rw [resumed small valid,missing_iff.mpr no]
    | present yes => rw [resumed small valid,scan_iff.mpr yes]

theorem Step.stable (step : Step g s c r) : r.after.valid g s := by
  cases step with
  | completed | finished | absent => trivial
  | present atIndex =>
    cases g with
    | false => rfl
    | true => exact ⟨atIndex.atIndex.bound,by intro eq;cases eq⟩

theorem Step.confirmed (step : Step g s c r) (yielded : r.item = .result m) :
    ∃ n i u, c = .ready n ∧ First s n i u ∧ m = single s i u ∧
      (g = true → r.write = some (.ofNat (i+1)) ∧ r.after = .ready (i+1)) ∧
      (g = false → r.write = none ∧ r.after = .afterSingle) := by
  cases step with
  | completed | finished | absent => cases yielded
  | @present n i u first =>
    cases g <;> cases yielded
    · exact ⟨n,i,u,rfl,first,rfl,(by intro eq;cases eq),fun _ => ⟨rfl,rfl⟩⟩
    · exact ⟨n,i,u,rfl,first,rfl,fun _ => ⟨rfl,rfl⟩,by intro eq;cases eq⟩

theorem Step.ended (step : Step g s c r) (endOfInput : r.item = .undefined) :
    r.after = .completed ∧ resume g s r.after = done := by
  cases step with
  | completed | finished | absent => exact ⟨rfl,rfl⟩
  | present => cases g <;> cases endOfInput

end JsProof.Objects.Strings.WordPattern
