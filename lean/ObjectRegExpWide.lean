import ObjectRegExpNamedExec
import ObjectRegExpRepeatWidth

/-! A quantified single-code-point atom, including finite maxima
larger than any feasible heap. The shortcut has a theorem against
the existing RepeatMatcher on every input. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpWide
open Values (Text Number)
open RegExpCore (Class Limit Code Hit character character_consumes character_forward)
open RegExpCore (Repeat scan scan_iff Scanned)

structure Rule where
  atom : Class
  lo : Nat
  hi : Option Nat
  greedy : Bool
  unicode : Bool
  deriving Lean.ToExpr

def Rule.program (p : Rule) : RegExpNames.Program :=
  ⟨.times p.lo p.hi p.greedy (.one p.atom),[],false,p.unicode⟩

def Rule.ordered (p : Rule) :=
  match p.hi with
  | none => true
  | some n => decide (p.lo ≤ n)

theorem ordered_iff {p : Rule} : p.ordered = true ↔ Limit p.lo p.hi := by
  unfold Rule.ordered
  cases p.hi with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some n => exact decide_eq_true_iff

variable {p : Rule} {s : Text}

theorem impossible (ord : p.ordered = true) (short : s.length < p.lo) (i : Nat) :
    p.program.code.attempt i s = none := by
  let r : Repeat := ⟨character (p.atom.accepts false),[],p.greedy⟩
  exact Repeat.too_short (r := r) (x := RegExpCore.initial i s) (k := some)
    (character_forward _) (character_consumes _) (ordered_iff.mp ord) short

theorem no_hit (ord : p.ordered = true) (short : s.length < p.lo) (i : Nat) :
    scan p.program.code i s = none := by
  apply scan_iff.mpr
  induction s generalizing i with
  | nil => exact .exhausted (impossible ord short i)
  | cons u s ih =>
    have lt : s.length < p.lo := Nat.lt_trans (Nat.lt_succ_self _) short
    exact .retry (impossible ord short i) rfl (ih lt _)

def alphabet (p : Rule) (s : Text) :=
  if p.unicode then RegExpUnicode.points (Strings.Iteration.split s) else s

theorem shorter (short : s.length < p.lo) (k : Nat) :
    (s.drop k).length < p.lo := by
  rw [List.length_drop]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) short

theorem short_search (ord : p.ordered = true) (short : (alphabet p s).length < p.lo)
    (n : Number) : p.program.find s n = none := by
  rw [RegExpNames.Program.find]
  unfold alphabet at short
  change (if p.unicode then _ else _) = none
  cases flag : p.unicode with
  | false =>
    rw [flag] at short
    rw [ite_eq_right (by decide : ¬false = true)] at short ⊢
    unfold Code.seek
    dsimp only
    split
    · exact no_hit ord (shorter short _) _
    · rfl
  | true =>
    rw [flag] at short
    rw [ite_eq_left rfl] at short ⊢
    unfold RegExpUnicode.search
    dsimp only
    split
    · rw [no_hit ord (shorter short _)]
      rfl
    · rfl

def Rule.fast (p : Rule) (s : Text) (n : Number) :=
  if p.ordered = true ∧ (alphabet p s).length < p.lo then none else p.program.find s n

theorem fast_eq (p : Rule) (s : Text) (n : Number) : p.fast s n = p.program.find s n := by
  rw [Rule.fast]
  split
  next both => exact (short_search both.1 both.2 n).symm
  next => rfl

theorem fast_iff {v : Number} {r : Option Hit} :
    p.fast s v = r ↔ p.program.Found s v r := by
  rw [fast_eq,RegExpNames.find_iff]

end JsProof.Objects.RegExpWide
