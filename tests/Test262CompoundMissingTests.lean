import Test262CompoundMissing
import Test262Reflexivity

/-!
Positive and negative controls over demand, rollback, constructor
checks, application of eval and the complete catch clause.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundMissing
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 2000000
set_option Elab.async false
#print axioms JsProof.Test262.CompoundMissing.lexAll
#print axioms JsProof.Test262.CompoundMissing.parse
#print axioms JsProof.Test262.CompoundMissing.Program.both
#print axioms JsProof.Test262.CompoundMissing.Fault.run
#print axioms JsProof.Test262.CompoundMissing.unbound_exact
#print axioms JsProof.Test262.CompoundMissing.lhs_exact
#print axioms JsProof.Test262.CompoundMissing.rhs_skipped
#print axioms JsProof.Test262.CompoundMissing.rhs_demanded
#print axioms JsProof.Test262.CompoundMissing.exact_iff
#print axioms JsProof.Test262.CompoundMissing.caught_iff
#print axioms JsProof.Test262.CompoundMissing.preserved
#print axioms JsProof.Test262.CompoundMissing.check_iff
#print axioms JsProof.Test262.CompoundMissing.safe_eval
#print axioms JsProof.Test262.CompoundMissing.unbound_not_global
#print axioms JsProof.Test262.CompoundMissing.pass
#print axioms JsProof.Test262.CompoundMissing.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def call (s : String) :=
  "assert.throws(ReferenceError,function(){eval('" ++ s ++ "');});"

theorem no_read : accepted (call "absent_2 %= 11;") = true := by kernel_rfl
theorem intrinsic : accepted (call "Infinity += 3;") = false := by kernel_rfl
theorem harness : accepted (call "assert -= 1;") = false := by kernel_rfl
theorem extra : accepted (call "missing += 4; foo();") = false := by kernel_rfl

def logical (op : String) :=
  "var value=5;assert.throws(ReferenceError,function(){value " ++ op ++
  " unresolved;});assert.sameValue(value,5);"

theorem demand : accepted (logical "&&=") = true := by kernel_rfl
theorem short : accepted (logical "||=") = false := by kernel_rfl

theorem handler : accepted
    "try{var x=6;var z=(x/=y);throw new Test262Error('late'+(z));}catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error('wrong'+(e));}}" = true := by kernel_rfl
end JsProof.Test262.CompoundMissing
