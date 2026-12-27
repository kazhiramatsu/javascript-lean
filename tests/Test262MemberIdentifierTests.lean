import Test262MemberIdentifier
import Test262Reflexivity

/-!
Small synthetic checks of the two declaration forms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MemberIdentifier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000
#print axioms JsProof.Objects.Assignment.run_iff
#print axioms JsProof.Objects.Assignment.Executes.unique
#print axioms JsProof.Objects.Assignment.normal_iff
#print axioms JsProof.Objects.Assignment.rhs_first
#print axioms JsProof.Objects.Assignment.write_failed
#print axioms JsProof.Objects.Assignment.write_thrown
#print axioms JsProof.Objects.Assignment.Property.write_iff
#print axioms JsProof.Objects.Assignment.Property.success
#print axioms JsProof.Objects.Assignment.Property.index_throw
#print axioms JsProof.Objects.Assignment.Property.rhs_throw
#print axioms JsProof.Objects.Assignment.Property.null_after_rhs
#print axioms JsProof.Objects.Assignment.Property.key_throws_after_rhs
#print axioms JsProof.Test262.MemberIdentifier.lexAll
#print axioms JsProof.Test262.MemberIdentifier.parse
#print axioms JsProof.Test262.MemberIdentifier.Program.both
#print axioms JsProof.Test262.MemberIdentifier.scanned
#print axioms JsProof.Test262.MemberIdentifier.identifier_source
#print axioms JsProof.Test262.MemberIdentifier.lexed
#print axioms JsProof.Test262.MemberIdentifier.member_valid
#print axioms JsProof.Test262.MemberIdentifier.unchanged_lookup
#print axioms JsProof.Test262.MemberIdentifier.observed_iff
#print axioms JsProof.Test262.MemberIdentifier.actual_value
#print axioms JsProof.Test262.MemberIdentifier.selection
#print axioms JsProof.Test262.MemberIdentifier.base_receiver
#print axioms JsProof.Test262.MemberIdentifier.frame_iff
#print axioms JsProof.Test262.MemberIdentifier.Frame.Passed.written
#print axioms JsProof.Test262.MemberIdentifier.run_iff
#print axioms JsProof.Test262.MemberIdentifier.plain
#print axioms JsProof.Test262.MemberIdentifier.call_receiver
#print axioms JsProof.Test262.MemberIdentifier.check_iff
#print axioms JsProof.Test262.MemberIdentifier.Passed.unique
#print axioms JsProof.Test262.MemberIdentifier.pass
#print axioms JsProof.Test262.MemberIdentifier.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem escaped : accepted
    "var o={};o.ret\\u0075rn=3;assert.sameValue(o['return'],3);" = true := by kernel_rfl

theorem braced : accepted
    "var m={};m./*dot*/\\u{79}ield=5;assert.sameValue(m['yield'],5);" = true := by kernel_rfl

theorem raw_name : accepted
    "var o={};o.in=2;assert.sameValue(o['in'],2);" = true := by kernel_rfl

def receiver := "let v='a';let o={[v]:4,f(){}};let f=()=>o;"
theorem computed : accepted (receiver ++ "f()[v]=12;") = true := by kernel_rfl
theorem direct : accepted (receiver ++ "o.a=7;") = true := by kernel_rfl
theorem old : accepted (receiver ++ "f().title=2;") = true := by kernel_rfl

theorem wrong_query : accepted
    "var q={};q.g=7;assert.sameValue(q['f'],7);" = false := by kernel_rfl

theorem wrong_value : accepted
    "var q={};q.g=7;assert.sameValue(q['g'],8);" = false := by kernel_rfl

theorem broken_escape : accepted
    "var q={};q.\\u006=7;assert.sameValue(q['a'],7);" = false := by kernel_rfl

theorem escaped_keyword : accepted
    "v\\u0061r q={};q.g=7;assert.sameValue(q['g'],7);" = false := by kernel_rfl

theorem reserved_binding : accepted
    "var for={};for.g=7;assert.sameValue(for['g'],7);" = false := by kernel_rfl

theorem special_setter : accepted
    "var q={};q.__proto__=7;assert.sameValue(q['__proto__'],7);" = false := by kernel_rfl

theorem arrow_break : accepted
    "let v='key';let o={[v]:2,f(){}};let f=()/*\n*/=>o;f()[v]=3;" = false := by kernel_rfl

theorem unchecked_tail : accepted (receiver ++ "o.x=1;throw 7;") = false := by kernel_rfl
end JsProof.Test262.MemberIdentifier
