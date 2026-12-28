import Test262WithStrict
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.WithStrict.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


theorem strict_body_enclosing_f :
    accepted .rejected "assert.throws(SyntaxError,function(){Function(\"  \\'use strict\\';var f1=function(){var o={};with(o){};}\");});" = true :=
  by kernel_rfl

theorem still_quoted :
    accepted .strict "Function(\"'use strict';var f1=Function('var o={};with(o){};')\");" = true :=
  by kernel_rfl

theorem escaped_directive_not_error :
    accepted .rejected "assert.throws(SyntaxError,function(){Function(\"'use\\\\x20strict';var o={};with(o){};\");});" = false :=
  by kernel_rfl

theorem successful_constructor_is_not_throwing :
    accepted .rejected "assert.throws(SyntaxError,function(){Function(\"'use strict';var f1=Function('var o={};with(o){};')\");});" = false :=
  by kernel_rfl

theorem illegal_even_without_invocation :
    accepted .strict "Function(\"'use strict';var o={};with(o){};\");" = false :=
  by kernel_rfl

theorem no_missing_brace :
    accepted .rejected "assert.throws(SyntaxError,function(){Function(\"'use strict';var o={};with(o){;\");});" = false :=
  by kernel_rfl

theorem block_ordinary :
    accepted .statement "with({}){'hello';}" = true :=
  by kernel_rfl

theorem skipped_asi :
    accepted .statement "if(false){with({})let // hi\nx=8;}" = true :=
  by kernel_rfl

theorem no_asi :
    accepted .statement "if(false){with({})let x=8;}" = false :=
  by kernel_rfl

theorem wrong_profile :
    accepted .strict "with({}){'hello';}" = false :=
  by kernel_rfl

theorem closing_call_required :
    accepted .strict "Function(\"'use strict';var f1=Function('var o={};with(o){};')\";" = false :=
  by kernel_rfl

end JsProof.Test262.WithStrict.Tests

#print axioms JsProof.Test262.WithStrict.Body
#print axioms JsProof.Test262.WithStrict.forbidden
#print axioms JsProof.Test262.WithStrict.Prohibited
#print axioms JsProof.Test262.WithStrict.forbidden_iff
#print axioms JsProof.Test262.WithStrict.Generated
#print axioms JsProof.Test262.WithStrict.create
#print axioms JsProof.Test262.WithStrict.rejected
#print axioms JsProof.Test262.WithStrict.created
#print axioms JsProof.Test262.WithStrict.metadata
#print axioms JsProof.Test262.WithStrict.independent
#print axioms JsProof.Test262.WithStrict.inert
#print axioms JsProof.Test262.WithStrict.inherits
#print axioms JsProof.Test262.WithStrict.trim
#print axioms JsProof.Test262.WithStrict.whitespace
#print axioms JsProof.Test262.WithStrict.trimmed
#print axioms JsProof.Test262.WithStrict.scan
#print axioms JsProof.Test262.WithStrict.scanned
#print axioms JsProof.Test262.WithStrict.scope
#print axioms JsProof.Test262.WithStrict.complete
#print axioms JsProof.Test262.WithStrict.fragments
#print axioms JsProof.Test262.WithStrict.decode
#print axioms JsProof.Test262.WithStrict.decoded
#print axioms JsProof.Test262.WithStrict.Mode
#print axioms JsProof.Test262.WithStrict.allowed
#print axioms JsProof.Test262.WithStrict.Program
#print axioms JsProof.Test262.WithStrict.family
#print axioms JsProof.Test262.WithStrict.literal
#print axioms JsProof.Test262.WithStrict.block
#print axioms JsProof.Test262.WithStrict.block_value
#print axioms JsProof.Test262.WithStrict.dead
#print axioms JsProof.Test262.WithStrict.inert_arms
#print axioms JsProof.Test262.WithStrict.initial
#print axioms JsProof.Test262.WithStrict.Observed
#print axioms JsProof.Test262.WithStrict.check
#print axioms JsProof.Test262.WithStrict.check_iff
#print axioms JsProof.Test262.WithStrict.blockRead
#print axioms JsProof.Test262.WithStrict.before
#print axioms JsProof.Test262.WithStrict.skippedRead
#print axioms JsProof.Test262.WithStrict.inserted
#print axioms JsProof.Test262.WithStrict.dynamicRead
#print axioms JsProof.Test262.WithStrict.completeBody
#print axioms JsProof.Test262.WithStrict.rejectedRead
#print axioms JsProof.Test262.WithStrict.parse
#print axioms JsProof.Test262.WithStrict.read
#print axioms JsProof.Test262.WithStrict.read_iff
#print axioms JsProof.Test262.WithStrict.Pass
#print axioms JsProof.Test262.WithStrict.pass
#print axioms JsProof.Test262.WithStrict.replay
#print axioms JsProof.Test262.WithStrict.no_strict_statement
#print axioms JsProof.Test262.WithStrict.no_strict_rejected
#print axioms JsProof.Test262.WithStrict.no_sloppy_constructor
#print axioms JsProof.Test262.WithStrict.Tests.strict_body_enclosing_f
#print axioms JsProof.Test262.WithStrict.Tests.still_quoted
#print axioms JsProof.Test262.WithStrict.Tests.escaped_directive_not_error
#print axioms JsProof.Test262.WithStrict.Tests.successful_constructor_is_not_throwing
#print axioms JsProof.Test262.WithStrict.Tests.illegal_even_without_invocation
#print axioms JsProof.Test262.WithStrict.Tests.no_missing_brace
#print axioms JsProof.Test262.WithStrict.Tests.block_ordinary
#print axioms JsProof.Test262.WithStrict.Tests.skipped_asi
#print axioms JsProof.Test262.WithStrict.Tests.no_asi
#print axioms JsProof.Test262.WithStrict.Tests.wrong_profile
#print axioms JsProof.Test262.WithStrict.Tests.closing_call_required
