import Test262RegExpModifierCreate
import Test262RegExpSymbolSplit
import Test262StringSplit
import Test262StringSplitArray
import Test262StringSplitApply

/-! Keep the original source for species construction. Only the matcher
parser sees an escaped solidus as a literal U+002F. Unescaped delimiter
characters and every other escape are rejected in this fragment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.StringSplitEval
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpModifier (Source createRx entered Entered)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpSymbolSplit (clone ops)
open RegExpTemplate (text)

def normalize : Text → Option Text
  | [] => some []
  | 92 :: 47 :: tail => do return 47 :: (← normalize tail)
  | 92 :: _ | 47 :: _ => none
  | c :: cs => do
    guard (32 ≤ c ∧ c < 127)
    return c :: (← normalize cs)

inductive Decodes : Text → Text → Prop where
  | done : Decodes [] []
  | slash : Decodes raw s → Decodes (92 :: 47 :: raw) (47 :: s)
  | symbol : 32 ≤ c ∧ c < 127 → c ≠ 92 → c ≠ 47 →
      Decodes raw s → Decodes (c :: raw) (c :: s)

theorem decoded (eq : normalize raw = some body) : Decodes raw body := by
  induction raw using normalize.induct generalizing body with
  | case1 => cases eq;exact .done
  | case2 xs ih =>
    rw [normalize] at eq
    obtain ⟨_,step,done⟩ := Assign.bind_some_iff.mp eq
    cases done;exact .slash (ih step)
  | case3 | case4 => simp only [normalize,reduceCtorEq] at eq
  | case5 c cs basic a b ih =>
    rw [normalize] at eq <;> try assumption
    obtain ⟨_,guarded,rest⟩ := Assign.bind_some_iff.mp eq
    have yes : 32 ≤ c ∧ c < 127 := by
      by_cases good : 32 ≤ c ∧ c < 127
      · exact good
      · simp [guard,good] at guarded
    obtain ⟨_,step,done⟩ := Assign.bind_some_iff.mp rest
    cases done;exact .symbol yes a b (ih step)

def source (s : Text) : Source := ⟨⟨s,some []⟩,false⟩

def valid (raw : Text) : Bool :=
  (!raw.isEmpty && raw.length ≤ 512) && (normalize raw).any fun p =>
    (RegExpModifier.compile (source p).x).isSome

def Admitted (raw : Text) :=
  raw.isEmpty = false ∧ raw.length ≤ 512 ∧
    ∃ p rx, Decodes raw p ∧ RegExpModifier.Decoded (source p).x rx

theorem admitted (ok : valid raw = true) : Admitted raw := by
  unfold valid at ok
  obtain ⟨base,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nonempty,small⟩ := Bool.and_eq_true_iff.mp base
  cases step : normalize raw with
  | none => rw [step] at rest;cases rest
  | some p =>
    rw [step] at rest
    change (RegExpModifier.compile (source p).x).isSome = true at rest
    cases made : RegExpModifier.compile (source p).x with
    | none => rw [made] at rest;cases rest
    | some q =>
      exact ⟨Bool.eq_false_iff.mpr (by intro bad;rw [bad] at nonempty;cases nonempty),of_decide_eq_true small,p,q,decoded step,
        RegExpModifier.decoded made⟩

end JsProof.Test262.StringSplitEval
