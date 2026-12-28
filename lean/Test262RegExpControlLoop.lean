import Test262RegExpGlyphExec
import Test262RegExpUnicodeLoopFor

/-! For each ASCII letter, compute the positive integer remainder
for the subject and concatenate the original character to the pattern
stem. These are independent inputs to the constructor and exec.
The flag starts true and remains true only if every row skips the
assignment to false. The final false loop guard is observable. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpControl
open Values (Text Number)
open Objects.Strings.Series (Singleton single Sum addition)
open RegExpGlyph (Frame Step step afterRow valid)
open StringFlags (Realm)
open RegExpModifier (initial)

structure Program where
  lo : Nat
  hi : Nat
  divisor : Nat
  deriving Repr, Lean.ToExpr

def Program.bounded (p : Program) :=
  0 < p.divisor ∧ p.divisor ≤ 65536 ∧ p.lo ≤ p.hi ∧
    ((65 ≤ p.lo ∧ p.hi ≤ 90) ∨ (97 ≤ p.lo ∧ p.hi ≤ 122))

instance (p : Program) : Decidable p.bounded :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ ((_ ∧ _) ∨ (_ ∧ _))))

def pattern (n : Nat) : Text := [92,99] ++ [n]

def scan (d i : Nat) : Nat → Bool
  | 0 => true
  | count+1 => valid (pattern i) (i%d) && scan d (i+1) count

def check (p : Program) :=
  decide p.bounded && scan p.divisor p.lo (p.hi+1-p.lo)

structure Remainder (n d r : Nat) : Prop where
  divisor : 0 < d
  exact : (Number.ofNat n).finiteUnits = some (false,n * 2^1074)
  scale : (Number.ofNat d).finiteUnits = some (false,d * 2^1074)
  quotient : ∃ q, n = d*q+r ∧ r < d
  rounded : (Number.ofNat r).finiteUnits = some (false,r * 2^1074)

theorem remainder (small : n < 65536) (positive : 0 < d) (bound : d ≤ 65536) :
    Remainder n d (n%d) := by
  have lt := Nat.mod_lt n positive
  exact ⟨positive,(single small).1,Number.natural_exact (Nat.le_trans bound (by decide)),
    ⟨n/d,(Nat.div_add_mod n d).symm,lt⟩,(single (Nat.lt_of_lt_of_le lt bound)).1⟩

structure Evaluated (p : Program) (i : Nat) : Prop where
  guardTrue : (Number.ofNat i).le (.ofNat p.hi) = true
  modulus : Remainder i p.divisor (i%p.divisor)
  subject : Singleton (i%p.divisor)
  suffix : Singleton i
  increment : Sum i 1

inductive Ran (p : Program) : Realm → Nat → Bool → Realm → Bool → Prop where
  | done : i = p.hi+1 → (Number.ofNat i).le (.ofNat p.hi) = false → Ran p r i b r b
  | next : Evaluated p i → Step r (pattern i) (i%p.divisor) t →
      Ran p t (i+1) b u result → Ran p r i b u result

theorem stable (ok : Ran p r i b t answer) : answer = b := by
  induction ok with
  | done => rfl
  | next _ _ _ ih => exact ih

theorem ran {r : Realm} {p : Program} (old : Frame r.heap) (bounded : p.bounded)
    (length : i+count = p.hi+1) (ok : scan p.divisor i count = true) :
    ∃ u, Ran p r i true u true ∧ Frame u.heap := by
  have small : p.hi ≤ 122 := bounded.2.2.2.elim
    (fun h => Nat.le_trans h.2 (by decide)) And.right
  have limit : p.hi ≤ 2^53 := Nat.le_trans small (by decide)
  induction count generalizing i r with
  | zero =>
    have eq : i = p.hi+1 := length
    refine ⟨r,.done eq ?_,old⟩
    rw [eq,Number.natural_le (Nat.le_trans (Nat.succ_le_succ small) (by decide)) limit,
      decide_eq_false (Nat.not_succ_le_self _)]
  | succ k ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    have before : i ≤ p.hi := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Nat.succ.inj length))
    have lt : i < 65536 := Nat.lt_of_le_of_lt before (Nat.lt_of_le_of_lt small (by decide))
    have rem := remainder lt bounded.1 bounded.2.1
    obtain ⟨_,_,remLt⟩ := rem.quotient
    have go : (Number.ofNat i).le (.ofNat p.hi) = true := by
      rw [Number.natural_le (Nat.le_trans before limit) limit,decide_eq_true before]
    have here : Evaluated p i := ⟨go,rem,single (Nat.lt_of_lt_of_le remLt bounded.2.1),
      single lt,addition lt⟩
    obtain ⟨now,more⟩ := step old first
    have tail : i+1+k = p.hi+1 := by rw [Nat.succ_add,← Nat.add_succ,length]
    obtain ⟨u,next,last⟩ := ih more tail rest
    exact ⟨u,.next here now next,last⟩

def Verified (p : Program) :=
  RegExpEscape.Installed ∧ p.bounded ∧
  ∃ t b, Ran p initial p.lo true t b ∧ Frame t.heap ∧ Harness.same (.flag b) (.flag true) = true

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨limit,body⟩ := Bool.and_eq_true_iff.mp ok
  have bounded := of_decide_eq_true limit
  obtain ⟨t,loop,frame⟩ := ran RegExpGlyph.start bounded
    (Nat.add_sub_of_le (Nat.le_succ_of_le bounded.2.2.1)) body
  exact ⟨RegExpEscape.installed,bounded,t,true,loop,frame,rfl⟩

end JsProof.Test262.RegExpControl
