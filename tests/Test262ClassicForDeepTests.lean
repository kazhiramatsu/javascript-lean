import Test262ClassicForDeep
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForDeep.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match ClassicForLabel.lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false

def trial : String := "try{__in__deepest__loop=__in__deepest__loop;}catch(e){throw new Test262Error('hoist');}\n__str=\"\";\nfor(index0=0;index0<=0;index0++){\nfor(index1=0;index1<=index0;index1++){\nfor(index2=0;index2<=index1;index2++){\nfor(index3=0;index3<=index2;index3++){\nfor(index4=0;index4<=index3;index4++){\nfor(index5=0;index5<=index4;index5++){\nfor(index6=0;index6<=index5;index6++){\nfor(index7=0;index7<=index6;index7++){\nfor(index8=0;index8<=index1;index8++){\nvar __in__deepest__loop;\n__str+=\"\"+index0+index1+index2+index3+index4+index5+index6+index7+index8+'\\n';\n}}}}}}}}}\nif(__str!=='000000000\\n'){throw new Test262Error('unexpected'+__str);}"

theorem first_only : accepted .sloppy trial = true := by kernel_rfl

theorem strictMismatch : accepted .both trial = false := by kernel_rfl

def declared := "var __str,index0,index1,index2,index3,index4,index5,index6,index7,index8;" ++ trial

theorem both_modes : accepted .both declared = true := by kernel_rfl

theorem no_cross_profile : accepted .sloppy declared = false := by kernel_rfl

theorem ancestor : accepted .sloppy
    "try{__in__deepest__loop=__in__deepest__loop;}catch(e){throw new Test262Error('hoist');}\n__str=\"\";\nfor(index0=0;index0<=0;index0++){\nfor(index1=0;index1<=index0;index1++){\nfor(index2=0;index2<=index1;index2++){\nfor(index3=0;index3<=index2;index3++){\nfor(index4=0;index4<=index3;index4++){\nfor(index5=0;index5<=index4;index5++){\nfor(index6=0;index6<=index5;index6++){\nfor(index7=0;index7<=index6;index7++){\nfor(index8=0;index8<=index7;index8++){\nvar __in__deepest__loop;\n__str+=\"\"+index0+index1+index2+index3+index4+index5+index6+index7+index8+'\\n';\n}}}}}}}}}\nif(__str!=='000000000\\n'){throw new Test262Error('unexpected'+__str);}" = false := by kernel_rfl

theorem missedProbe : accepted .sloppy
    "try{__in__deepest__loop=index1;}catch(e){throw new Test262Error('hoist');}\n__str=\"\";\nfor(index0=0;index0<=0;index0++){\nfor(index1=0;index1<=index0;index1++){\nfor(index2=0;index2<=index1;index2++){\nfor(index3=0;index3<=index2;index3++){\nfor(index4=0;index4<=index3;index4++){\nfor(index5=0;index5<=index4;index5++){\nfor(index6=0;index6<=index5;index6++){\nfor(index7=0;index7<=index6;index7++){\nfor(index8=0;index8<=index1;index8++){\nvar index1;\n__str+=\"\"+index0+index1+index2+index3+index4+index5+index6+index7+index8+'\\n';\n}}}}}}}}}\nif(__str!=='000000000\\n'){throw new Test262Error('unexpected'+__str);}" = false := by kernel_rfl

theorem forbiddenPostfix : accepted .sloppy
    "try{__in__deepest__loop=__in__deepest__loop;}catch(e){throw new Test262Error('hoist');}\n__str=\"\";\nfor(index0=0;index0<=0;index0++){\nfor(index1=0;index1<=index0;index1++){\nfor(index2=0;index2<=index1;index2\n++){\nfor(index3=0;index3<=index2;index3++){\nfor(index4=0;index4<=index3;index4++){\nfor(index5=0;index5<=index4;index5++){\nfor(index6=0;index6<=index5;index6++){\nfor(index7=0;index7<=index6;index7++){\nfor(index8=0;index8<=index1;index8++){\nvar __in__deepest__loop;\n__str+=\"\"+index0+index1+index2+index3+index4+index5+index6+index7+index8+'\\n';\n}}}}}}}}}\nif(__str!=='000000000\\n'){throw new Test262Error('unexpected'+__str);}" = false := by kernel_rfl

theorem mismatch : accepted .sloppy "try{__in__deepest__loop=__in__deepest__loop;}catch(e){throw new Test262Error('hoist');}\n__str=\"\";\nfor(index0=0;index0<=0;index0++){\nfor(index1=0;index1<=index0;index1++){\nfor(index2=0;index2<=index1;index2++){\nfor(index3=0;index3<=index2;index3++){\nfor(index4=0;index4<=index3;index4++){\nfor(index5=0;index5<=index4;index5++){\nfor(index6=0;index6<=index5;index6++){\nfor(index7=0;index7<=index6;index7++){\nfor(index8=0;index8<=index1;index8++){\nvar __in__deepest__loop;\n__str+=\"\"+index0+index1+index2+index3+index4+index5+index6+index7+index8+'\\n';\n}}}}}}}}}\nif(__str!=='000000001\\n'){throw new Test262Error('unexpected'+__str);}" = false :=
  by kernel_rfl

theorem suffix : accepted .sloppy (trial ++ "index8++;") = false := by kernel_rfl

theorem late_bound :
    available 0 [.root 1,.ancestor 1] = false := by kernel_rfl


end JsProof.Test262.ClassicForDeep.Tests

#print axioms JsProof.Test262.ClassicForDeep.Row
#print axioms JsProof.Test262.ClassicForDeep.Rows
#print axioms JsProof.Test262.ClassicForDeep.Bound
#print axioms JsProof.Test262.ClassicForDeep.lookup
#print axioms JsProof.Test262.ClassicForDeep.Bound.read
#print axioms JsProof.Test262.ClassicForDeep.Bound.valid
#print axioms JsProof.Test262.ClassicForDeep.available
#print axioms JsProof.Test262.ClassicForDeep.Binary
#print axioms JsProof.Test262.ClassicForDeep.lookup_inside
#print axioms JsProof.Test262.ClassicForDeep.read_inside
#print axioms JsProof.Test262.ClassicForDeep.Band
#print axioms JsProof.Test262.ClassicForDeep.width
#print axioms JsProof.Test262.ClassicForDeep.rows
#print axioms JsProof.Test262.ClassicForDeep.line
#print axioms JsProof.Test262.ClassicForDeep.text
#print axioms JsProof.Test262.ClassicForDeep.text_append
#print axioms JsProof.Test262.ClassicForDeep.member_band
#print axioms JsProof.Test262.ClassicForDeep.child_binary
#print axioms JsProof.Test262.ClassicForDeep.dimensions
#print axioms JsProof.Test262.ClassicForDeep.Child
#print axioms JsProof.Test262.ClassicForDeep.Frame
#print axioms JsProof.Test262.ClassicForDeep.inside
#print axioms JsProof.Test262.ClassicForDeep.counter
#print axioms JsProof.Test262.ClassicForDeep.falls
#print axioms JsProof.Test262.ClassicForDeep.appended
#print axioms JsProof.Test262.ClassicForDeep.release
#print axioms JsProof.Test262.ClassicForDeep.evaluate
#print axioms JsProof.Test262.ClassicForDeep.Table
#print axioms JsProof.Test262.ClassicForDeep.board
#print axioms JsProof.Test262.ClassicForDeep.finalText
#print axioms JsProof.Test262.ClassicForDeep.answer
#print axioms JsProof.Test262.ClassicForDeep.unroll
#print axioms JsProof.Test262.ClassicForDeep.finished
#print axioms JsProof.Test262.ClassicForDeep.unfold_counter
#print axioms JsProof.Test262.ClassicForDeep.flatten
#print axioms JsProof.Test262.ClassicForDeep.Nested
#print axioms JsProof.Test262.ClassicForDeep.nested
#print axioms JsProof.Test262.ClassicForDeep.line_digits
#print axioms JsProof.Test262.ClassicForDeep.Mode
#print axioms JsProof.Test262.ClassicForDeep.Name
#print axioms JsProof.Test262.ClassicForDeep.Layout
#print axioms JsProof.Test262.ClassicForDeep.headSites
#print axioms JsProof.Test262.ClassicForDeep.inlineVar
#print axioms JsProof.Test262.ClassicForDeep.Layout.permitted
#print axioms JsProof.Test262.ClassicForDeep.Name.admitted
#print axioms JsProof.Test262.ClassicForDeep.hoisted
#print axioms JsProof.Test262.ClassicForDeep.probed
#print axioms JsProof.Test262.ClassicForDeep.Cell
#print axioms JsProof.Test262.ClassicForDeep.initial
#print axioms JsProof.Test262.ClassicForDeep.Cell.put
#print axioms JsProof.Test262.ClassicForDeep.Cell.self
#print axioms JsProof.Test262.ClassicForDeep.self_access
#print axioms JsProof.Test262.ClassicForDeep.binding
#print axioms JsProof.Test262.ClassicForDeep.strict_rejects_implicit
#print axioms JsProof.Test262.ClassicForDeep.later_write
#print axioms JsProof.Test262.ClassicForDeep.BoundNames
#print axioms JsProof.Test262.ClassicForDeep.bindings
#print axioms JsProof.Test262.ClassicForDeep.shape
#print axioms JsProof.Test262.ClassicForDeep.scope_ok
#print axioms JsProof.Test262.ClassicForDeep.cardinality
#print axioms JsProof.Test262.ClassicForDeep.Program
#print axioms JsProof.Test262.ClassicForDeep.check
#print axioms JsProof.Test262.ClassicForDeep.Printed
#print axioms JsProof.Test262.ClassicForDeep.check_iff
#print axioms JsProof.Test262.ClassicForDeep.ix
#print axioms JsProof.Test262.ClassicForDeep.allIndices
#print axioms JsProof.Test262.ClassicForDeep.deepest
#print axioms JsProof.Test262.ClassicForDeep.prelude
#print axioms JsProof.Test262.ClassicForDeep.probe
#print axioms JsProof.Test262.ClassicForDeep.probes
#print axioms JsProof.Test262.ClassicForDeep.boundToken
#print axioms JsProof.Test262.ClassicForDeep.heads
#print axioms JsProof.Test262.ClassicForDeep.appendRow
#print axioms JsProof.Test262.ClassicForDeep.finish
#print axioms JsProof.Test262.ClassicForDeep.scriptBody
#print axioms JsProof.Test262.ClassicForDeep.choose
#print axioms JsProof.Test262.ClassicForDeep.read
#print axioms JsProof.Test262.ClassicForDeep.read_mode
#print axioms JsProof.Test262.ClassicForDeep.Pass
#print axioms JsProof.Test262.ClassicForDeep.pass_both
#print axioms JsProof.Test262.ClassicForDeep.pass_sloppy
#print axioms JsProof.Test262.ClassicForDeep.replay
#print axioms JsProof.Test262.ClassicForDeep.no_strict_implicit
#print axioms JsProof.Test262.ClassicForDeep.Tests.first_only
#print axioms JsProof.Test262.ClassicForDeep.Tests.strictMismatch
#print axioms JsProof.Test262.ClassicForDeep.Tests.both_modes
#print axioms JsProof.Test262.ClassicForDeep.Tests.no_cross_profile
#print axioms JsProof.Test262.ClassicForDeep.Tests.ancestor
#print axioms JsProof.Test262.ClassicForDeep.Tests.missedProbe
#print axioms JsProof.Test262.ClassicForDeep.Tests.forbiddenPostfix
#print axioms JsProof.Test262.ClassicForDeep.Tests.mismatch
#print axioms JsProof.Test262.ClassicForDeep.Tests.suffix
#print axioms JsProof.Test262.ClassicForDeep.Tests.late_bound
