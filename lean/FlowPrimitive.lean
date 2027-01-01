import FlowNumber
import Test262BinaryBits
import Correspondence

/-!
ECMA-262 §§6.1.6, 7.1, 7.2 and 13. A missing result denotes an operation
outside this pure fragment. An abrupt result is an actual JS exception.
No implicit call to an object's conversion hooks occurs here.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Flow
open Values (Datum Number Text)
open Test262.BinaryScript.Big (complement band bxor bor shift)

def truth : Val → Bool
  | .primitive x => x.truth
  | .symbol _ | .object _ => true

def nullish : Val → Bool
  | .primitive x => x.nullish
  | .symbol _ | .object _ => false

/-- A Boolean result requests the right operand exactly when true.
None denotes a strict operator, whose two operands both need evaluation. -/
def shortCircuit (op : Binary) (left : Val) : Option Bool :=
  match op with
  | .andOp => some (truth left)
  | .orOp => some (!truth left)
  | .coalesce => some (nullish left)
  | _ => none

def strictEqual : Val → Val → Bool
  | .primitive (.number x), .primitive (.number y) => x.strictEqual y
  | .primitive (.big x), .primitive (.big y) => decide (x = y)
  | .primitive (.flag x), .primitive (.flag y) => x == y
  | x, y => decide (x = y)

/-- BigInts stay separate, and parsing numeric strings is out of scope. -/
private def numeric : Datum → Option Number
  | .undef => some .nan
  | .null => some .posZero
  | .flag b => some (if b then .ofNat 1 else .posZero)
  | .number x => some x
  | .big _ | .text _ => none

def unary (op : Unary) (v : Val) : Option (Exit Val) :=
  match op with
  | .not => some (.ok (flag (!truth v)))
  | .voidOp => some (.ok .undef)
  | .pos => match v with
    | .object _ => none
    | .symbol _ | .primitive (.big _) => some (.error .typeError)
    | .primitive d => (numeric d).map fun n => .ok (number n)
  | .complement => match v with
    | .object _ => none
    | .symbol _ => some (.error .typeError)
    | .primitive (.big z) => some (.ok (big (complement z)))
    | .primitive d => (numeric d).map fun n => .ok (number (Numeric.complement n))
  | .neg => match v with
    | .object _ => none
    | .symbol _ => some (.error .typeError)
    | .primitive (.big z) => some (.ok (big (-z)))
    | .primitive d => (numeric d).map fun n => .ok (number n.negate)

/-- ECMA-262 §6.1.6.2.3. As in the BigInt profile, only materialization
has a size budget. It cannot mask the negative exponent exception. -/
def powerBig (x y : Int) : Option (Exit Val) :=
  if y < 0 then some (.error .rangeError)
  else if x = 0 then some (.ok (big (if y = 0 then 1 else 0)))
  else if x = 1 then some (.ok (big 1))
  else if x = -1 then some (.ok (big (if y % 2 = 0 then 1 else -1)))
  else if (x.natAbs.log2+1) * y.toNat ≤ 8192 then some (.ok (big (x^y.toNat)))
  else none

private def integers (op : Binary) (x y : Int) : Option (Exit Val) :=
  match op with
  | .add => some (.ok (big (x+y)))
  | .sub => some (.ok (big (x-y)))
  | .mul => some (.ok (big (x*y)))
  | .exp => powerBig x y
  | .shl => (shift x y).map fun z => .ok (big z)
  | .shr => (shift x (-y)).map fun z => .ok (big z)
  | .ushr => some (.error .typeError)
  | .band => some (.ok (big (band x y)))
  | .bxor => some (.ok (big (bxor x y)))
  | .bor => some (.ok (big (bor x y)))
  | .div => if y = 0 then some (.error .rangeError) else some (.ok (big (x.tdiv y)))
  | .rem => if y = 0 then some (.error .rangeError) else some (.ok (big (x.tmod y)))
  | .lt => some (.ok (flag (decide (x < y))))
  | .le => some (.ok (flag (decide (x ≤ y))))
  | .gt => some (.ok (flag (decide (y < x))))
  | .ge => some (.ok (flag (decide (y ≤ x))))
  | _ => none

/-- JavaScript compares UTF-16 code units, including unpaired surrogates. -/
def textLess : Text → Text → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | x::xs, y::ys => if x = y then textLess xs ys else decide (x < y)

private def strings (op : Binary) (x y : Text) : Option (Exit Val) :=
  match op with
  | .add => if (Datum.text (x ++ y)).wellFormed then some (.ok (text (x ++ y))) else none
  | .lt => some (.ok (flag (textLess x y)))
  | .le => some (.ok (flag (!textLess y x)))
  | .gt => some (.ok (flag (textLess y x)))
  | .ge => some (.ok (flag (!textLess x y)))
  | _ => none

private def operate (op : Binary) (left right : Val) : Option (Exit Val) :=
  match left,right with
  | .object _,_ | _,.object _ => none
  | .symbol _,_ | _,.symbol _ => some (.error .typeError)
  | .primitive (.big x),.primitive (.big y) => integers op x y
  | .primitive (.text x),.primitive (.text y) => strings op x y
  | .primitive (.big x),.primitive y => (numeric y).bind (Numeric.mixed op true x)
  | .primitive x,.primitive (.big y) => (numeric x).bind (Numeric.mixed op false y)
  | .primitive x,.primitive y => do Numeric.binary op (← numeric x) (← numeric y)

def binary (op : Binary) (left right : Val) : Option (Exit Val) :=
  match op with
  | .andOp | .orOp | .coalesce => none
  | .eq => some (.ok (flag (strictEqual left right)))
  | .ne => some (.ok (flag (!strictEqual left right)))
  | _ => operate op left right

theorem concatenate (a b : Text) :
    binary .add (text a) (text b) = some (.ok (text (a ++ b))) ↔
    Text.Representable (a ++ b) := by
  change (if (Datum.text (a ++ b)).wellFormed then some _ else none) = _ ↔ _
  rw [← show (Datum.text (a ++ b)).wellFormed = true ↔ Text.Representable (a ++ b)
    from Datum.wellFormed_iff _]
  split
  · next ok => exact ⟨fun _ => ok, fun _ => rfl⟩
  · next bad => exact ⟨nofun, fun h => False.elim (bad h)⟩

theorem div_big (x y : Int) (h : y ≠ 0) :
    binary .div (big x) (big y) = some (.ok (big (x.tdiv y))) := by
  change (if y = 0 then some (.error .rangeError : Exit Val) else some _) = _
  rw [ite_eq_right h]

theorem rem_big (x y : Int) (h : y ≠ 0) :
    binary .rem (big x) (big y) = some (.ok (big (x.tmod y))) := by
  change (if y = 0 then some (.error .rangeError : Exit Val) else some _) = _
  rw [ite_eq_right h]

private theorem remainder_magnitude (x y : Int) :
    x.tmod y = (if x < 0 then -Int.ofNat (x.natAbs % y.natAbs)
                          else Int.ofNat (x.natAbs % y.natAbs)) := by
  cases x with
  | ofNat => cases y <;> rfl
  | negSucc a => rw [ite_eq_left (Int.negSucc_lt_zero a)]; cases y <;> rfl

private theorem remainder_sign (x y : Int) :
    (x.tmod y).sign = (if x.tmod y = 0 then 0 else x.sign) := by
  rw [remainder_magnitude]
  cases x with
  | ofNat a =>
    cases a with
    | zero =>
      change (Int.ofNat (0 % y.natAbs)).sign =
        if Int.ofNat (0 % y.natAbs) = 0 then 0 else (0 : Int).sign
      rw [Nat.zero_mod]
      rfl
    | succ a =>
      change (Int.ofNat (a.succ % y.natAbs)).sign =
        if Int.ofNat (a.succ % y.natAbs) = 0 then 0 else _
      cases a.succ % y.natAbs <;> rfl
  | negSucc a =>
    rw [ite_eq_left (Int.negSucc_lt_zero a)]
    change (-Int.ofNat (a.succ % y.natAbs)).sign =
      if -Int.ofNat (a.succ % y.natAbs) = 0 then 0 else (Int.negSucc a).sign
    cases a.succ % y.natAbs <;> rfl

/-- Unlike Euclidean remainder, a nonzero BigInt remainder takes
the dividend's sign, including when the divisor is negative. -/
theorem signed_remainder (x y : Int) (h : y ≠ 0) :
    ∃ q r, binary .div (big x) (big y) = some (.ok (big q)) ∧
      binary .rem (big x) (big y) = some (.ok (big r)) ∧
      Truncated x y q ∧ q*y+r = x ∧ r.natAbs < y.natAbs ∧
      r.sign = (if r = 0 then 0 else x.sign) := by
  refine ⟨_,_,div_big x y h,rem_big x y h,(truncated_iff h).mpr rfl,
    Int.tdiv_mul_add_tmod x y,?_,remainder_sign x y⟩
  rw [remainder_magnitude]
  split
  · rw [Int.natAbs_neg]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr h)
  · exact Nat.mod_lt _ (Int.natAbs_pos.mpr h)

theorem strict_self (v : Val) :
    strictEqual v v = true ↔ v ≠ number .nan := by
  cases v with
  | primitive d =>
    cases d with
    | number n =>
      rw [strictEqual,Number.strictEqual_self]
      exact ⟨fun ne eq => ne (Datum.number.inj (Objects.Value.primitive.inj eq)),
        fun ne eq => ne (congrArg number eq)⟩
    | flag b => cases b <;> exact ⟨fun _ => nofun, fun _ => rfl⟩
    | _ => exact ⟨fun _ => nofun, fun _ => decide_eq_true rfl⟩
  | _ => exact ⟨fun _ => nofun, fun _ => decide_eq_true rfl⟩

namespace Bridge

def logical : Values.Logical → Binary
  | .andOp => .andOp
  | .orOp => .orOp
  | .coalesce => .coalesce

theorem controls (op : Values.Logical) (d : Datum) (y : Val) :
    shortCircuit (logical op) (.primitive d) = some (op.takesRight d.out) ∧
    binary (logical op) (.primitive d) y = none := by
  cases op <;> exact ⟨rfl,rfl⟩

def value : JsProof.Value → Val
  | .big z => big z
  | .boolean b => flag b

def operation : Op → Binary
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .eq => .eq
  | .andOp => .andOp
  | .orOp => .orOp

def result : JsProof.Completion → Exit Val
  | .ret x => .ok (value x)
  | .rangeError => .error .rangeError

/-- Only these completions can be produced by the M1 arithmetic rules. -/
def project : Exit Val → Option JsProof.Completion
  | .ok (.primitive (.big x)) => some (.ret (.big x))
  | .ok (.primitive (.flag b)) => some (.ret (.boolean b))
  | .error .rangeError => some .rangeError
  | _ => none

theorem roundtrip (out : JsProof.Completion) : project (result out) = some out := by
  cases out with
  | ret v => cases v <;> rfl
  | rangeError => rfl

theorem truth_value (x : JsProof.Value) : truth (value x) = x.truth := by
  cases x <;> rfl

theorem strict_value (x y : JsProof.Value) : strictEqual (value x) (value y) = x.eqv y := by
  cases x <;> cases y <;> rfl

private theorem outside (v : Option Number) :
    (v.map fun n => .ok (number n)).bind project = none := by
  cases v <;> rfl

theorem projection (op : Op) (x y : JsProof.Value) :
    (binary (operation op) (value x) (value y)).bind project = calculate op x y := by
  cases op <;> cases x <;> cases y <;> first | rfl | exact outside _ | skip
  rename_i a b
  by_cases h : b = 0
  · cases h; rfl
  · change (binary .div (big a) (big b)).bind project = _
    rw [div_big a b h,calculate,ite_eq_right h]
    rfl

theorem arithmetic {op x y out} :
    Arithmetic op x y out ↔ binary (operation op) (value x) (value y) = some (result out) := by
  constructor
  · intro step
    cases step with
    | div nonzero cut =>
      rw [←(truncated_iff nonzero).mp cut]
      exact div_big _ _ nonzero
    | eq => exact congrArg (fun b => some (Except.ok (flag b))) (strict_value _ _)
    | _ => rfl
  · intro observed
    apply arithmetic_iff.mpr
    rw [←projection,observed]
    exact roundtrip _

end Bridge
end JsProof.Flow
