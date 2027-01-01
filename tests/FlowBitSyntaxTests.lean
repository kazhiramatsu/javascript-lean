import FlowSpecs
import Test262Reflexivity

/-! Bitwise binding powers, longest tokens and rejected assignment targets. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.BitSyntaxTests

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

theorem bit_grammar_rhs :
    observe "function go(){return (1 << 2 + 1)===8 && (8 >> 2-1)===4;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_lhs :
    observe "function go(){return (1+1 << 1)===4 && (2*3 >>> 1)===3;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_left :
    observe "function go(){return (8 >> 1 << 2)===16 && (8 >>> 1 >> 1)===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_relational :
    observe "function go(){return 1 << 2 > 1 && 1 < 8 >> 2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_equal :
    observe "function go(){return (2 & 2===2)===0 && (2===2 | 2)===3;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_bitwise :
    observe "function go(){return (1 | 1 ^ 3 & 2) === 3 && (1 ^ 2 & 1) === 1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_logical :
    observe "function go(){return (0 || 1 | 2)===3 && (2 & 1 && 7)===0 && (2 | 0 ?? 3)===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_coalescing :
    observe "function go(){return (0 ?? 1 | 2)===0 && (1 | 0 && 2)===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_ternary :
    observe "function go(){return (0 ^ 1 ? 5 : 6) === 5;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_power :
    observe "function go(){return (~2n)**2n===9n && (2n ** ~(-3n))===4n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_private :
    observe "function go(){class C{#x; has(o){return #x in o | 0}}let c=new C();return c.has(c)===1 && c.has({})===0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_in :
    observe "function go(){return (1<<2 in {4:true}) && (1===1 & 'x' in {x:7})===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_instance :
    observe "function go(){class C{}return (new C() instanceof C ^ false)===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_compound :
    observe "function go(){let a=1;let b=4;a<<=b>>>=1;return a===4 && b===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_longs :
    observe "function go(){let a=5;a&=3;a||=4;a&&=2;a|=1;a^=5;a<<=3;a>>=1;return a===24;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_grammar_unary :
    observe "function go(){return ~2n ** 3n;}" =
      .parsedError := by kernel_rfl

theorem bit_grammar_unary_chain :
    observe "function go(){return ~~2n ** 2n;}" =
      .parsedError := by kernel_rfl

theorem bit_grammar_no_new :
    observe "function go(){return new ~1;}" =
      .parsedError := by kernel_rfl

theorem bit_grammar_no_heritage :
    observe "function go(){class C extends ~1{}return true;}" =
      .parsedError := by kernel_rfl

theorem bit_grammar_bad_target :
    observe "function go(){return 0|=1;}" =
      .parsedError := by kernel_rfl

theorem bit_grammar_optional :
    observe "function go(){let o={};o?.x ^= 1;return true;}" =
      .parsedError := by kernel_rfl

theorem bit_grammar_missing :
    observe "function go(){let x=1;return x >>>= ;}" =
      .parsedError := by kernel_rfl

theorem bit_grammar_tokens :
    observe "function go(){return 4 > > 1;}" =
      .parsedError := by kernel_rfl

theorem bit_grammar_compound_target :
    observe "function go(){let a=1;let b=3;return a ^ b &= 1;}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.BitSyntaxTests

#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_rhs
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_lhs
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_left
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_relational
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_equal
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_bitwise
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_logical
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_coalescing
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_ternary
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_power
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_private
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_in
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_instance
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_compound
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_longs
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_unary
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_unary_chain
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_no_new
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_no_heritage
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_bad_target
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_optional
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_missing
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_tokens
#print axioms JsProof.Flow.BitSyntaxTests.bit_grammar_compound_target
