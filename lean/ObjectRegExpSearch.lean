import ObjectRegExpCompile
import ObjectRegExpUnitDispatch

/-! ECMA-262 (2025) §22.2.7.2 steps 2–14. The scan includes the
position just past the final unit. It never tries to match beyond it.
Sticky failure stops immediately. On success every earlier candidate
was rejected and the match end fits within the original subject. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open Values (Text Number)

structure Code where
  pattern : Pattern
  captures : Nat
  global : Bool
  sticky : Bool
  fold : Bool := false
  deriving Lean.ToExpr, Repr, DecidableEq

def Code.stateful (p : Code) := p.global || p.sticky
def Code.start (p : Code) (v : Number) :=
  if p.stateful then ArraySearch.toLength (ArraySearch.truncate v) else 0

def initial (i : Nat) (suffix : Text) : Cursor := ⟨i,suffix,[]⟩
def Code.attempt (p : Code) (i : Nat) (suffix : Text) :=
  compile p.fold p.pattern (initial i suffix) some

structure Hit where
  start : Cursor
  stop : Cursor
  deriving Lean.ToExpr, Repr, DecidableEq

abbrev Result := Option Hit
def last : Result → Nat
  | none => 0
  | some a => a.stop.index

def scan (p : Code) (i : Nat) (s : Text) : Result :=
  match p.attempt i s with
  | some z => some ⟨initial i s,z⟩
  | none =>
    match s with
    | [] => none
    | _ :: tail => if p.sticky then none else scan p (i+1) tail

inductive Scanned (p : Code) : Nat → Text → Result → Prop where
  | found : p.attempt i s = some z → Scanned p i s (some ⟨initial i s,z⟩)
  | exhausted : p.attempt i [] = none → Scanned p i [] none
  | blocked : p.attempt i (u :: s) = none → p.sticky = true → Scanned p i (u :: s) none
  | retry : p.attempt i (u :: s) = none → p.sticky = false → Scanned p (i+1) s r →
      Scanned p i (u :: s) r

variable {p : Code} {i j : Nat} {s : Text} {r : Result} {a : Hit}

theorem scanned (p : Code) (i : Nat) (s : Text) : Scanned p i s (scan p i s) := by
  induction s generalizing i with
  | nil =>
    rw [scan]
    cases result : p.attempt i [] with
    | none => exact .exhausted result
    | some => exact .found result
  | cons u s ih =>
    rw [scan]
    cases result : p.attempt i (u :: s) with
    | some => exact .found result
    | none =>
      cases sticky : p.sticky with
      | true => exact .blocked result sticky
      | false => exact .retry result sticky (ih _)

theorem scan_iff : scan p i s = r ↔ Scanned p i s r := by
  constructor
  · intro eq;subst r;exact scanned ..
  · intro hit
    induction hit with
    | found success => rw [scan.eq_def,success]
    | exhausted miss => rw [scan,miss]
    | blocked miss sticky => rw [scan,miss,sticky];rfl
    | retry miss normal _ ih => rw [scan,miss,normal];exact ih

theorem Scanned.bounds (ok : Scanned p i s (some a)) :
    i ≤ a.start.index ∧ Before a.start a.stop ∧ a.start.index + a.start.rest.length = i+s.length := by
  generalize eq : some a = r at ok
  induction ok with
  | found hit => cases eq;exact ⟨Nat.le_refl _,matched hit,rfl⟩
  | exhausted | blocked => cases eq
  | @retry j u t r _ _ _ ih =>
    obtain ⟨low,matched,high⟩ := ih eq
    exact ⟨Nat.le_trans (Nat.le_succ _) low,matched,
      by rw [high,List.length_cons,Nat.succ_add,Nat.add_succ]⟩

theorem Scanned.sticky_start (ok : Scanned p i s (some a)) (on : p.sticky = true) :
    a.start.index = i := by
  cases ok with
  | found => rfl
  | retry _ off => rw [off] at on;cases on

theorem Scanned.earlier (ok : Scanned p i s (some a)) (lower : i ≤ j)
    (upper : j < a.start.index) : p.attempt j (s.drop (j-i)) = none := by
  generalize eq : some a = r at ok
  induction ok with
  | found => cases eq;exact False.elim (Nat.not_lt_of_le lower upper)
  | exhausted | blocked => cases eq
  | @retry b u t r miss _ _ ih =>
    cases Nat.eq_or_lt_of_le lower with
    | inl same => subst j;rw [Nat.sub_self];exact miss
    | inr less =>
      have step : j-b = j-(b+1)+1 := by
        have h := Nat.sub_add_cancel less
        exact (Nat.sub_eq_of_eq_add (by rw [Nat.add_assoc,Nat.add_comm 1];exact h.symm))
      rw [step,List.drop_succ_cons]
      exact ih less eq

def Code.seek (p : Code) (s : Text) (lastIndex : Number) : Result :=
  let i := p.start lastIndex
  if i ≤ s.length then scan p i (s.drop i) else none

def Code.Selected (p : Code) (s : Text) (v : Number) (r : Result) :=
  let i := p.start v
  if i ≤ s.length then Scanned p i (s.drop i) r else r = none

theorem seek_iff : p.seek s v = r ↔ p.Selected s v r := by
  unfold Code.seek Code.Selected
  dsimp only
  split
  · exact scan_iff
  · exact eq_comm

theorem bounded (ok : p.Selected s v r) : last r ≤ s.length := by
  cases r with
  | none => exact Nat.zero_le _
  | some a =>
    unfold Code.Selected at ok
    dsimp only at ok
    split at ok
    next small =>
      obtain ⟨_,matched,high⟩ := ok.bounds
      have width := matched.bounded.2
      rw [high,List.length_drop,Nat.add_sub_cancel' small] at width
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq width)
    next => cases ok

theorem exact_last (ok : p.Selected s v r) (bound : s.length ≤ ArraySearch.limit) :
    ArraySearch.truncate (.ofNat (last r)) = .natural (last r) :=
  ArraySearch.trunc_nat (Nat.le_trans (Nat.le_trans (bounded ok) bound) (by decide))

end JsProof.Objects.RegExpCore
