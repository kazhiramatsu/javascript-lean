import Test262BinaryOrder

/-!
ECMA-262 2025 §§7.2.13–14. Two references compare by identity.
The nullish cases cannot invoke user code. At most one operand of
abstract equality undergoes ToPrimitive, with the default hint.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

open NumberOps (scale numerator)
open Objects.Compound (chain)

def sameInteger (i : Int) (n : Number) : Bool :=
  decide (numerator (.number n) = some (i * (scale : Int)))

theorem sameInteger_iff (i : Int) (n : Number) :
    sameInteger i n = true ↔ NumberOps.Exact (.number n) i :=
  decide_eq_true_eq.to_iff

def flagNumber : V → V
  | .primitive (.flag b) => num (if b then 1 else 0)
  | v => v

def primitiveEq (left right : V) : Option Bool :=
  match flagNumber left, flagNumber right with
  | .object _,_ | _,.object _ => none
  | .primitive (.text s),.primitive (.number n)
  | .primitive (.number n),.primitive (.text s) =>
    (NumericText.toNumber s).map (Number.strictEqual n)
  | .primitive (.text s),.primitive (.big i)
  | .primitive (.big i),.primitive (.text s) => some (decide (BigIntText.parse s = some i))
  | .primitive (.big i),.primitive (.number n)
  | .primitive (.number n),.primitive (.big i) => some (sameInteger i n)
  | .primitive .undef,.primitive .null | .primitive .null,.primitive .undef => some true
  | x,y => some (ObjectBox.strict x y)

theorem string_big_eq (s : Text) (i : Int) :
    primitiveEq (.primitive (.text s)) (.primitive (.big i)) = some true ↔
      BigIntText.Literal s i := by
  change some (decide (BigIntText.parse s = some i)) = some true ↔ _
  rw [Option.some.injEq, decide_eq_true_eq, BigIntText.parse_iff]

theorem number_big_eq (n : Number) (i : Int) :
    primitiveEq (.primitive (.number n)) (.primitive (.big i)) = some true ↔
      NumberOps.Exact (.number n) i := by
  change some (sameInteger i n) = some true ↔ _
  rw [Option.some.injEq, sameInteger_iff]

abbrev Run := Option (Objects.Outcome State V)

def coerce (h : World) (hint : Option Conversion.Hint) (x : V) : Run :=
  Conversion.Exotic.run Compound.conversion Compound.arithmetic.symbol h hint x

abbrev Coerced (h : World) (hint : Option Conversion.Hint) (v : V) :=
  Conversion.Exotic.Converts Compound.conversion Compound.arithmetic.symbol h hint v

theorem coerce_iff : coerce h hint v = some out ↔ Coerced h hint v out :=
  Conversion.Exotic.run_iff

def finishEq (h : World) (invert : Bool) (x y : V) : Run :=
  (primitiveEq x y).map fun b => (.normal (flag (b != invert)),h)

def loose (h : World) (invert : Bool) (x y : V) : Run :=
  match x,y with
  | .object i,.object j => some (.normal (flag (decide (i = j) != invert)),h)
  | .object _,.primitive .null | .object _,.primitive .undef
  | .primitive .null,.object _ | .primitive .undef,.object _ => some (.normal (flag invert),h)
  | .object _,v => chain (coerce h none x) fun a t => finishEq t invert a v
  | v,.object _ => chain (coerce h none y) fun b t => finishEq t invert v b
  | a,b => finishEq h invert a b

theorem identity (h : World) (i j : ObjectId) (invert : Bool) :
    loose h invert (.object i) (.object j) =
      some (.normal (flag (decide (i = j) != invert)),h) := rfl

theorem nullish (h : World) (i : ObjectId) :
    loose h false (.object i) (.primitive .null) = some (.normal (flag false),h) ∧
    loose h true (.primitive .undef) (.object i) = some (.normal (flag true),h) :=
  ⟨rfl,rfl⟩

theorem flag_string (b : Bool) (s : Text) :
    primitiveEq (flag b) (.primitive (.text s)) =
      (NumericText.toNumber s).map (Number.strictEqual (.ofNat (if b then 1 else 0))) := by
  cases b <;> rfl

theorem left_conversion {h t : World} {x : V} (eq : Coerced h none (.object i) (.normal x,t)) :
    loose h inv (.object i) (.primitive (.number n)) =
      finishEq t inv x (.primitive (.number n)) := by
  change chain (coerce h none (.object i)) _ = _
  rw [coerce_iff.mpr eq]
  rfl

theorem right_conversion {h t : World} {x : V} (eq : Coerced h none (.object i) (.normal x,t)) :
    loose h inv (.primitive (.text s)) (.object i) =
      finishEq t inv (.primitive (.text s)) x := by
  change chain (coerce h none (.object i)) _ = _
  rw [coerce_iff.mpr eq]
  rfl

end JsProof.Test262.BinaryScript
