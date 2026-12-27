import ObjectRegExpExec
import ObjectArraySearchWindow

/-! ECMA-262 (2025) §§22.2.7.3 and 22.2.9.1. On an empty global
match the current lastIndex is read *after* the conversion of entry 0.
ToLength is followed by AdvanceStringIndex and an ordinary strict Set.
An out-of-bounds index still advances by one. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpExec
open Values (Text Number)
open ArraySearch (limit toLength truncate)
open Outcome (after Follows)

def twoUnits (s : Text) (i : Nat) :=
  match s.unitAt i,s.unitAt (i+1) with
  | some u,some v => decide (Text.SurrogatePair u v)
  | _,_ => false

def advance (s : Text) (i : Nat) (full : Bool) :=
  if full && twoUnits s i then i+2 else i+1

variable {s : Text}

theorem pair (a : s.unitAt i = some u) (b : s.unitAt (i+1) = some v)
    (valid : Text.SurrogatePair u v) :
    advance s i true = i+2 ∧ s.codePointAt i = some (Text.pairPoint u v) := by
  rw [advance,twoUnits,a,b]
  exact ⟨ite_eq_left (decide_eq_true valid),Text.codePointAt_pair a b valid⟩

theorem past (h : s.length ≤ i+1) (full : Bool) : advance s i full = i+1 := by
  have no : s.unitAt (i+1) = none := by rw [Text.unitAt,dite_eq_right (Nat.not_lt_of_ge h)]
  rw [advance,twoUnits,no]
  cases s.unitAt i <;> cases full <;> rfl

theorem safe (small : s.length ≤ limit) (lo : i ≤ limit) (full : Bool) :
    advance s i full ≤ 2^53 := by
  by_cases enough : s.length ≤ i+1
  · rw [past enough full]
    exact Nat.succ_le_succ lo
  · have le := Nat.le_trans (Nat.lt_of_not_ge enough) small
    rw [advance]
    split
    · exact Nat.le_trans le (by decide)
    · exact Nat.succ_le_succ lo

def index (s : Text) (full : Bool) (n : Number) : Number :=
  .ofNat (advance s (toLength (truncate n)) full)

theorem exact_index (small : s.length ≤ limit) (n : Number) (full : Bool) :
    ArraySearch.truncate (index s full n) =
      .natural (advance s (toLength (truncate n)) full) :=
  ArraySearch.trunc_nat (safe small (ArraySearch.length_bounded _) _)

variable {S : Type} {ops : Ops S} {h : Heap S} {r i : ObjectId} {full : Bool}

def update (ops : Ops S) (s : Text) (full : Bool) (r i : ObjectId)
    (n : Number) (h : Heap S) : Option (Outcome S (Option ObjectId)) :=
  after (Objects.set ops.setter h r lastKey
    (.primitive (.number (index s full n))) (.object r) ops.fuel)
    fun yes t => some (if yes then (.normal (some i),t) else (.typeError,t))

def Updated (ops : Ops S) (s : Text) (full : Bool) (r i : ObjectId)
    (n : Number) (h : Heap S) :=
  Follows (Objects.Set ops.setter h r lastKey
    (.primitive (.number (index s full n))) (.object r) ops.fuel)
    (fun yes t out => (if yes then (.normal (some i),t) else (.typeError,t)) = out)

theorem update_iff : update ops s full r i n h = some out ↔ Updated ops s full r i n h out :=
  Outcome.after_iff (fun _ => set_iff.symm) (fun _ _ => ⟨Option.some.inj,congrArg some⟩)

def bump (ops : Ops S) (s : Text) (full : Bool) (r i : ObjectId) (h : Heap S) :=
  after (get ops h r lastKey) fun value t =>
    after (Strings.toNumber ops.strings t value) (update ops s full r i)

def Bumped (ops : Ops S) (s : Text) (full : Bool) (r i : ObjectId) (h : Heap S) :=
  Follows (Read ops h r lastKey) fun value t =>
    Follows (Strings.Coerced ops.strings t value .number ops.strings.codec.asNumber)
      (Updated ops s full r i)

theorem bump_iff : bump ops s full r i h = some out ↔ Bumped ops s full r i h out :=
  Outcome.after_iff (fun _ => read_iff) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => update_iff

end JsProof.Objects.RegExpExec
