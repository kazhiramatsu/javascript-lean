import ObjectRegExpAnchoredDot

/-! A lone surrogate is a single input element in both modes.
A well-formed pair is a single input element only in Unicode mode.
The multiline flag is observationally irrelevant on these inputs. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDot
open Values (Text Number)
open RegExpCore (scan)
open RegExpContext (walk)
open RegExpUnicode (points locate search result)
open Strings.Iteration (split)

inductive One : Text → Prop where
  | single : c < 65536 → One [c]
  | pair : Text.SurrogatePair u v → One [u,v]

def admitted : Text → Bool
  | [c] => decide (c < 65536)
  | [u,v] => decide (Text.SurrogatePair u v)
  | _ => false

theorem one_iff : admitted s = true ↔ One s := by
  constructor
  · intro ok
    rw [admitted.eq_def] at ok
    split at ok
    · exact .single (of_decide_eq_true ok)
    · exact .pair (of_decide_eq_true ok)
    · cases ok
  · intro proof
    cases proof with
    | single valid => exact decide_eq_true valid
    | pair yes => exact decide_eq_true yes

structure Flags where
  unicode : Bool
  allLines : Bool
  multi : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def selected (f : Flags) (s : Text) (n : Number) :=
  if f.unicode then RegExpUnicode.search .ecma2025 (code f.allLines) s n
  else (code f.allLines).seek s n

def attempt (s : Text) (a m : Bool) := walk (matcher s a m) false 0 s

def matchesAt (f : Flags) (s : Text) :=
  if f.unicode then
    let xs := split s
    (attempt (points xs) f.allLines f.multi).map (result .ecma2025 s xs 0)
  else attempt s f.allLines f.multi

theorem unicode_one (ok : One s) :
    ∃ c, points (split s) = [c] ∧ locate (split s) 0 = 0 := by
  cases ok with
  | @single c _ => exact ⟨c,rfl,rfl⟩
  | @pair u v yes =>
    rw [split,ite_eq_left yes]
    exact ⟨Text.pairPoint u v,rfl,rfl⟩

theorem accurate (ok : One s) (f : Flags) (n : Number) :
    selected f s n = matchesAt f s := by
  rw [selected,matchesAt]
  split
  next =>
    obtain ⟨c,elements,atStart⟩ := unicode_one ok
    rw [RegExpUnicode.search]
    dsimp only
    have zero : (code f.allLines).start n = 0 := rfl
    rw [zero,ite_eq_left (Nat.zero_le _),atStart,List.drop_zero,elements,attempt,one]
  next =>
    rw [RegExpCore.Code.seek]
    dsimp only
    have zero : (code f.allLines).start n = 0 := rfl
    rw [zero,ite_eq_left (Nat.zero_le _),List.drop_zero,attempt]
    cases ok with
    | single => rw [one]
    | pair yes => rw [paired yes,long]

theorem singleton (u : Nat) (a : Bool) :
    (scan (code a) 0 [u]).isSome = (RegExpUnit.Atom.dot a).accept u := by
  have head : (code a).attempt 0 [u] =
      (if (dot a).accepts false u then some ⟨1,[],[]⟩ else none) := rfl
  rw [scan,head,dot_exact]
  cases (RegExpUnit.Atom.dot a).accept u <;> rfl

theorem supplementary (pair : Text.SurrogatePair u v) (f : Flags) (n : Number) :
    (selected f [u,v] n).isSome = f.unicode := by
  rw [accurate (.pair pair),matchesAt]
  split
  next active =>
    have high : 8233 < Text.pairPoint u v :=
      Nat.lt_of_lt_of_le (by decide : 8233 < 65536) (Nat.le_add_left _ _)
    have yes : (RegExpUnit.Atom.dot f.allLines).accept (Text.pairPoint u v) = true := by
      cases f.allLines with
      | true => rfl
      | false =>
        have yes := above high
        rw [RegExpContext.lineBreak] at yes
        cases p : (RegExpUnit.Atom.dot false).accept (Text.pairPoint u v) with
        | true => rfl
        | false => rw [p] at yes;cases yes
    rw [split,ite_eq_left pair]
    change ((attempt [Text.pairPoint u v] _ _).map _).isSome = _
    rw [Option.isSome_map,attempt,one,singleton,yes,active]
  next off => rw [attempt,paired pair,Bool.eq_false_iff.mpr off];rfl

theorem basic (valid : c < 65536) (f : Flags) (n : Number) :
    (selected f [c] n).isSome = (RegExpUnit.Atom.dot f.allLines).accept c := by
  rw [accurate (.single valid),matchesAt]
  split
  · change ((attempt [c] _ _).map _).isSome = _
    rw [Option.isSome_map,attempt,one,singleton]
  · rw [attempt,one,singleton]

theorem multiline (ok : One s) (f : Flags) (n : Number) :
    (selected {f with multi := true} s n).isSome =
    (selected {f with multi := false} s n).isSome := by
  cases ok with
  | single valid => rw [basic valid,basic valid]
  | pair yes => rw [supplementary yes,supplementary yes]

end JsProof.Objects.RegExpDot
