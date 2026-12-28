import ObjectRegExpNestExpected
import Test262RegExpSweep
import NumberOrder

/-! Repeated string concatenation for the two dynamic loops.
The proof builds all intermediate results from one size bound.
The text remains representable and all counter operations are exact. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNest
open Objects
open Values (Text Number)
open Objects.RegExpNest (copies opening closing spelling captures size)
open StringScripts (World)
open RegExpSweep (Input)

structure Valid (s : Text) (n : Nat) : Prop where
  text : Strings.allowed s = true
  letters : s.all Strings.WordPattern.word = true
  size : s.length ≤ 1024
  depth : n ≤ 512

theorem Valid.small (ok : Valid s n) : n < Arrays.maxLength :=
  Nat.lt_of_le_of_lt ok.depth (by decide)

theorem Valid.exact (ok : Valid s n) : n+1 ≤ 2^53 :=
  Nat.le_trans (Nat.succ_le_succ ok.depth) (by decide)

theorem Valid.slots (ok : Valid s n) (g : Bool) : captures g n < Arrays.maxLength := by
  cases g with
  | true => exact ok.small
  | false => exact Nat.zero_lt_succ _

theorem valid_copies {p : Text} (ok : Text.Valid p) (n : Nat) : Text.Valid (copies p n) := by
  induction n with
  | zero => exact fun _ m => by cases m
  | succ n ih => exact Text.valid_append.mpr ⟨ok,ih⟩

theorem Valid.assembled (ok : Valid s n) (g : Bool) : Strings.allowed (spelling g s n) = true := by
  have op : Strings.allowed (opening g) = true := by cases g <;> rfl
  have close : Strings.allowed closing = true := rfl
  apply Strings.allowed_iff.mpr
  refine ⟨Text.valid_append.mpr ⟨Text.valid_append.mpr
    ⟨valid_copies (Strings.allowed_iff.mp op).1 _,(Strings.allowed_iff.mp ok.text).1⟩,
    valid_copies (Strings.allowed_iff.mp close).1 _⟩,?_⟩
  have short : (opening g).length ≤ 3 := by cases g <;> decide
  rw [spelling,List.length_append,List.length_append,Objects.RegExpNest.size,Objects.RegExpNest.size]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ok.depth short) ok.size)
    (Nat.mul_le_mul_right _ ok.depth)) (by decide)

theorem left {s t : Text} (allowed : Strings.allowed (s++t) = true) : Strings.allowed s = true := by
  obtain ⟨chars,width⟩ := Strings.allowed_iff.mp allowed
  rw [List.length_append] at width
  exact Strings.allowed_iff.mpr ⟨(Text.valid_append.mp chars).1,
    Nat.le_trans (Nat.le_add_right _ _) width⟩

structure Increment (i : Nat) : Prop where
  before : (Number.ofNat i).finiteUnits = some (false,i * 2^1074)
  after : (Number.ofNat (i+1)).finiteUnits = some (false,i * 2^1074 + 2^1074)

theorem increment (safe : i+1 ≤ 2^53) : Increment i :=
  ⟨Number.natural_exact (Nat.le_of_succ_le safe),
    by rw [Number.natural_exact safe,Nat.succ_mul]⟩

inductive Build (h : World) (part : Text) (limit : Nat) : Nat → Text → Text → Prop
  | done : (Number.ofNat limit).lt (.ofNat limit) = false → Build h part limit limit s s
  | step : (Number.ofNat i).lt (.ofNat limit) = true →
      Input.Evaluated h (.add s part) t → Increment i →
      Build h part limit (i+1) t result → Build h part limit i s result

theorem build (h : World) (small : limit ≤ 2^53) (enough : i+k = limit)
    (valid : Strings.allowed (s ++ copies part k) = true) :
    Build h part limit i s (s ++ copies part k) := by
  induction k generalizing i s with
  | zero =>
    rw [Nat.add_zero] at enough
    subst i
    rw [copies,List.append_nil]
    exact .done (by rw [Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl _)])
  | succ k ih =>
    rw [copies,← List.append_assoc] at valid ⊢
    have next : i+1+k = limit := by rw [Nat.succ_add];exact enough
    have bound : i < limit := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq next)
    have safe := Nat.le_trans bound small
    exact .step (by rw [Number.natural_lt (Nat.le_of_succ_le safe) small,decide_eq_true bound])
      (Input.evaluated (t:=.add s part) (left valid) _) (increment safe) (ih next valid)

def Built (s : Text) (g : Bool) (n : Nat) (h : World) :=
  Build h (opening g) n 0 [] (copies (opening g) n) ∧
  Input.Evaluated h (.add (copies (opening g) n) s) (copies (opening g) n ++ s) ∧
  Build h closing n 0 (copies (opening g) n ++ s) (spelling g s n)

theorem Valid.built (ok : Valid s n) (g : Bool) (h : World) : Built s g n h := by
  have all := ok.assembled g
  have first := left all
  have start := left first
  have safe := Nat.le_of_succ_le ok.exact
  exact ⟨build h safe (Nat.zero_add n) (s:=[]) start,
    Input.evaluated (t:=.add (copies (opening g) n) s) first _,build h safe (Nat.zero_add n) all⟩

end JsProof.Test262.RegExpNest
