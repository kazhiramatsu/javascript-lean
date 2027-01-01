import FlowSpecs
import Test262Reflexivity

/-! Signed infinite BigInt digits and the 32-bit Number boundary. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.BitTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2000 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem bits_wide :
    observe "function go(){return ((1n << 120n) | 3n) >> 119n === 2n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_sign :
    observe "function go(){return (-1n ^ 2n**100n) === -(2n**100n)-1n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_extend :
    observe "function go(){return (-1n & 2n**101n) === 2n**101n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_double :
    observe "function go(){let n=-123456789012345678901234567890n;return ~~n===n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_not_zero :
    observe "function go(){return ~0n===-1n && ~(-1n)===0n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_signed :
    observe "function go(){return ~3n === -4n && ~(-4n)===3n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_floor :
    observe "function go(){return -3n>>1n===-2n && 7n<<-1n===3n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_reverse :
    observe "function go(){return -7n>>-2n===-28n && -7n<<-2n===-2n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_count :
    observe "function go(){return 2n<<32n===8589934592n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_logical_shift :
    observe "function go(){return 0n>>>0n;}" =
      .done (.error .typeError) := by kernel_rfl

theorem bits_reverse_error :
    observe "function go(){return (-1n) >>> -999999999999999999999n;}" =
      .done (.error .typeError) := by kernel_rfl

theorem bits_mixed :
    observe "function go(){return 1n & 1;}" =
      .done (.error .typeError) := by kernel_rfl

theorem bits_mixed_not :
    observe "function go(){return 1 ^ ~2n;}" =
      .done (.error .typeError) := by kernel_rfl

theorem bits_mixed_shift :
    observe "function go(){return 0 << 0n;}" =
      .done (.error .typeError) := by kernel_rfl

theorem bits_primitive :
    observe "function go(){return ~undefined===-1 && ~true===-2 && ~null===-1 && ~'3.91'===-4;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_compact :
    observe "function go(){return ~-1===0 && Object.is(~-1, 0) && ~(0/0)===-1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_zero :
    observe "function go(){return ('4294967295'>>>0)===4294967295 && (~'4294967295')===0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_mask :
    observe "function go(){return (1<<32)===1 && (1<<-1)===-2147483648;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_signed_shift :
    observe "function go(){return (-1>>0)===-1 && (2147483648>>31)===-1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_positive_count :
    observe "function go(){return (1 << 33.9) === 2 && 8 >> 34 === 2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_unsigned :
    observe "function go(){return (-1>>>0)===4294967295 && (-1>>>1)===2147483647;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_unsigned_neg :
    observe "function go(){return (-1>>>-1)===1 && (-1>>>-32)===4294967295;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_truncate :
    observe "function go(){return (-3.9&7)===5 && (2.99|8.1)===10 && (-2.1^1.8)===-1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_high :
    observe "function go(){return (4294967295|0)===-1 && (4294967297^1)===0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_input :
    observe "function go(){return ('0b101'&'3')===1 && (true^false)===1 && (undefined|8)===8;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_limits :
    observe "function go(){return (~Infinity)===-1 && (NaN<<12)===0 && (-Infinity>>0)===0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bits_symbol :
    observe "function go(){return ~Symbol.toPrimitive;}" =
      .done (.error .typeError) := by kernel_rfl

theorem bits_budget :
    observe "function go(){return 2n<<4097n;}" =
      .blocked "binary conversion" := by kernel_rfl

theorem bits_budget_reverse :
    observe "function go(){return 2n>>-4097n;}" =
      .blocked "binary conversion" := by kernel_rfl

end JsProof.Flow.BitTests

#print axioms JsProof.Flow.BitTests.bits_wide
#print axioms JsProof.Flow.BitTests.bits_sign
#print axioms JsProof.Flow.BitTests.bits_extend
#print axioms JsProof.Flow.BitTests.bits_double
#print axioms JsProof.Flow.BitTests.bits_not_zero
#print axioms JsProof.Flow.BitTests.bits_signed
#print axioms JsProof.Flow.BitTests.bits_floor
#print axioms JsProof.Flow.BitTests.bits_reverse
#print axioms JsProof.Flow.BitTests.bits_count
#print axioms JsProof.Flow.BitTests.bits_logical_shift
#print axioms JsProof.Flow.BitTests.bits_reverse_error
#print axioms JsProof.Flow.BitTests.bits_mixed
#print axioms JsProof.Flow.BitTests.bits_mixed_not
#print axioms JsProof.Flow.BitTests.bits_mixed_shift
#print axioms JsProof.Flow.BitTests.bits_primitive
#print axioms JsProof.Flow.BitTests.bits_compact
#print axioms JsProof.Flow.BitTests.bits_zero
#print axioms JsProof.Flow.BitTests.bits_mask
#print axioms JsProof.Flow.BitTests.bits_signed_shift
#print axioms JsProof.Flow.BitTests.bits_positive_count
#print axioms JsProof.Flow.BitTests.bits_unsigned
#print axioms JsProof.Flow.BitTests.bits_unsigned_neg
#print axioms JsProof.Flow.BitTests.bits_truncate
#print axioms JsProof.Flow.BitTests.bits_high
#print axioms JsProof.Flow.BitTests.bits_input
#print axioms JsProof.Flow.BitTests.bits_limits
#print axioms JsProof.Flow.BitTests.bits_symbol
#print axioms JsProof.Flow.BitTests.bits_budget
#print axioms JsProof.Flow.BitTests.bits_budget_reverse
