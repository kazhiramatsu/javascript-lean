import Test262StringUnitsTable
import Test262UriCodecOctet
import Test262UriBitsExact
import Test262LiteralSpaceRead
import Test262NumericSpacesLoop

/-!
One tuple of four nested counters per UTF-16 code unit. The uppercase hex spelling feeds the existing StringNumericLiteral decoder and the exact Number-to-code-unit operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CommentUnits
open JsProof.Values (Text Number)
open JsProof.Objects
open GeneratorMeta (ascii key num str)
open NumericSpaces (Steps)
open UriCodec (hex hex_iff)
open LiteralSpace (isLine line_iff)
open Objects.Assign (bind_some_iff)

structure Digits where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Digits.Valid (q : Digits) := q.a < 16 ∧ q.b < 16 ∧ q.c < 16 ∧ q.d < 16

def Digits.rank (q : Digits) := ((q.a * 16 + q.b) * 16 + q.c) * 16 + q.d

def Digits.spell (q : Digits) : Text := [hex q.a,hex q.b,hex q.c,hex q.d]

def digits (u : Nat) : Digits :=
  ⟨u / 16 / 16 / 16,(u / 16 / 16) % 16,(u / 16) % 16,u % 16⟩

theorem digits_valid (small : u < 65536) : (digits u).Valid := by
  have x : u / 16 < 4096 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr small
  have y : u / 16 / 16 < 256 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr x
  exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr y,
    Nat.mod_lt _ (by decide : 0 < 16),Nat.mod_lt _ (by decide : 0 < 16),
    Nat.mod_lt _ (by decide : 0 < 16)⟩

theorem pack (n : Nat) : n / 16 * 16 + n % 16 = n := by
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem complete (u : Nat) : (digits u).rank = u := by
  change ((u/16/16/16*16+u/16/16%16)*16+u/16%16)*16+u%16 = u
  rw [pack,pack,pack]

theorem unpack (k : Nat) (small : d < 16) :
    (k*16 + d)/16 = k ∧ (k*16 + d)%16 = d :=
  (Nat.div_mod_unique (by decide : 0 < 16)).mpr
    ⟨by rw [Nat.add_comm,Nat.mul_comm],small⟩

variable {q : Digits}

theorem Digits.inverse (ok : q.Valid) : digits q.rank = q := by
  have low := unpack ((q.a*16+q.b)*16+q.c) ok.2.2.2
  have middle := unpack (q.a*16+q.b) ok.2.2.1
  have high := unpack q.a ok.2.1
  rw [digits,Digits.rank,low.1,low.2,middle.1,middle.2,high.1,high.2]

theorem Digits.limit (ok : q.Valid) : q.rank < 65536 := by
  have a : q.a ≤ 15 := Nat.le_of_lt_succ ok.1
  have b : q.b ≤ 15 := Nat.le_of_lt_succ ok.2.1
  have c : q.c ≤ 15 := Nat.le_of_lt_succ ok.2.2.1
  have d : q.d ≤ 15 := Nat.le_of_lt_succ ok.2.2.2
  have x := Nat.add_le_add (Nat.mul_le_mul_right 16 a) b
  have y := Nat.add_le_add (Nat.mul_le_mul_right 16 x) c
  exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_right 16 y) d)

theorem unique (small : u < 65536) :
    ∃ q : Digits, q.Valid ∧ q.rank = u ∧ ∀ other : Digits, other.Valid → other.rank = u → other = q := by
  refine ⟨digits u,digits_valid small,complete _,?_⟩
  intro other valid eq
  rw [← eq,Digits.inverse valid]

theorem parsed (ok : q.Valid) :
    NumericText.scan 16 0 0 q.spell = ⟨q.rank,4,[]⟩ := by
  unfold Digits.spell
  rw [NumericText.scan,hex_iff ok.1]
  change NumericText.scan 16 (0*16+q.a) 1 [hex q.b,hex q.c,hex q.d] = _
  rw [NumericText.scan,hex_iff ok.2.1,Nat.zero_mul,Nat.zero_add]
  change NumericText.scan 16 (q.a*16+q.b) 2 [hex q.c,hex q.d] = _
  rw [NumericText.scan,hex_iff ok.2.2.1]
  change NumericText.scan 16 ((q.a*16+q.b)*16+q.c) 3 [hex q.d] = _
  rw [NumericText.scan,hex_iff ok.2.2.2]
  rfl

theorem digit_nonspace (bounded : n < 16) : NumericText.space (hex n) = false := by
  have table : NumericSpaces.checks (fun i => !(NumericText.space (hex i))) 0 16 = true := by
    decide +kernel
  have yes := (NumericSpaces.checks_iff _ _ _).mp table n (Nat.zero_le _) bounded
  cases eq : NumericText.space (hex n) with
  | false => rfl
  | true => rw [eq] at yes;cases yes

theorem numeric (ok : q.Valid) :
    NumericText.toNumber (48::120::q.spell) = some (Number.ofNat q.rank) := by
  have trim : NumericText.trim (48::120::q.spell) = 48::120::q.spell := by
    change (List.dropWhile NumericText.space [hex q.d,hex q.c,hex q.b,hex q.a,120,48]).reverse = _
    rw [List.dropWhile_cons,digit_nonspace ok.2.2.2]
    rfl
  rw [NumericText.toNumber,ite_eq_left (by exact (show 6 ≤ 1024 by decide)),trim]
  change NumericText.evaluate (NumericText.integer 16 q.spell) = _
  rw [NumericText.integer,parsed ok]
  exact UriBits.ratio (Nat.le_trans (Nat.le_of_lt (Digits.limit ok)) (by decide)) (by decide : 0 < 1)
    (Nat.mul_one _).symm

theorem unit (ok : q.Valid) :
    StringUnits.Invoke (.text (48::120::q.spell)) [q.rank] :=
  .text StringUnits.available ((NumericText.toNumber_iff _ _).mp (numeric ok))
    (Objects.Strings.Series.single (Digits.limit ok)).2.2.2

end JsProof.Test262.CommentUnits
