import Test262ClassInnerName
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ClassInnerName.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : Assignment.cause .expression .method = .invalidConstructor := by kernel_rfl
example : Assignment.cause .declaration .method = .body := by kernel_rfl
example : Assignment.trap 9 (.object 6) [] Assignment.observe =
    (.throwValue .undef,Assignment.observe) := by kernel_rfl
example : invokes .expression 11 9 (.object 12) [] initialE =
    (.throwValue .undef,initialE) := by kernel_rfl
example : invokes .expression 11 10 (.object 11) [] initialE =
    (.throwValue .undef,initialE) := by kernel_rfl
example : inspect "var C2;class C{constructor(){C2=C;} m(){C2=C;} get x(){C2=C;} set x(_){C2=C;}}\nnew C();assert.sameValue(C,C2,'identity');\nC2=undefined;new C().m();assert.sameValue(C,C2,'identity');\nC2=undefined;new C().x;assert.sameValue(C,C2,'identity');\nC2=undefined;new C().x=1;assert.sameValue(C,C2,'identity');" = some true := by kernel_rfl
example : inspect "var Cc;var Cm;var Cgx;var Csx;var Cv=class C{constructor(){assert.sameValue(C,Cv,'identity');Cc=C;} m(){assert.sameValue(C,Cv,'identity');Cm=C;} get x(){assert.sameValue(C,Cv,'identity');Cgx=C;} set x(_){assert.sameValue(C,Cv,'identity');Csx=C;}};\nnew Cv();assert.sameValue(Cc,Cv,'identity');\nnew Cv().m();assert.sameValue(Cm,Cv,'identity');\nnew Cv().x;assert.sameValue(Cgx,Cv,'identity');\nnew Cv().x=1;assert.sameValue(Csx,Cv,'identity');" = some true := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){class C{constructor(){C=42;}};new C();});\nassert.throws(TypeError,function(){new (class C{constructor(){C=42;}});});\nassert.throws(TypeError,function(){class C{m(){C=42;}};new C().m();});\nassert.throws(TypeError,function(){new (class C{m(){C=42;}}).m();});\nassert.throws(TypeError,function(){class C{get x(){C=42;}};new C().x;});\nassert.throws(TypeError,function(){(new (class C{get x(){C=42;}})).x;});\nassert.throws(TypeError,function(){class C{set x(_){C=42;}};new C().x=15;});\nassert.throws(TypeError,function(){(new (class C{set x(_){C=42;}})).x=15;});" = some true := by kernel_rfl
example : inspect "var C2;class C{constructor(){C2=C;} m(){C2=C;} get x(){C2=C;} set x(_){C2=C;}}\nnew C();assert.sameValue(C,C2,'identity');\nnew C().m();assert.sameValue(C,C2,'identity');\nC2=undefined;new C().x;assert.sameValue(C,C2,'identity');\nC2=undefined;new C().x=1;assert.sameValue(C,C2,'identity');" = none := by kernel_rfl
example : inspect "var Cc;var Cm;var Cgx;var Csx;var Cv=class C{constructor(){assert.sameValue(Cv,C,'identity');Cc=C;} m(){assert.sameValue(C,Cv,'identity');Cm=C;} get x(){assert.sameValue(C,Cv,'identity');Cgx=C;} set x(_){assert.sameValue(C,Cv,'identity');Csx=C;}};\nnew Cv();assert.sameValue(Cc,Cv,'identity');\nnew Cv().m();assert.sameValue(Cm,Cv,'identity');\nnew Cv().x;assert.sameValue(Cgx,Cv,'identity');\nnew Cv().x=1;assert.sameValue(Csx,Cv,'identity');" = none := by kernel_rfl
example : inspect "var Cc;var Cm;var Cgx;var Csx;var Cv=class C{constructor(){assert.sameValue(C,Cv,'identity');Cc=C;} m(){assert.sameValue(C,Cv,'identity');Cm=C;} get x(){assert.sameValue(C,Cv,'identity');Cm=C;} set x(_){assert.sameValue(C,Cv,'identity');Csx=C;}};\nnew Cv();assert.sameValue(Cc,Cv,'identity');\nnew Cv().m();assert.sameValue(Cm,Cv,'identity');\nnew Cv().x;assert.sameValue(Cgx,Cv,'identity');\nnew Cv().x=1;assert.sameValue(Csx,Cv,'identity');" = none := by kernel_rfl
example : inspect "var C2;class C{constructor(){C2=C;} m(){C2=C;} get x(){C2=C;} set x(_){C2=C;}}\nnew C();assert.sameValue(C,C2,'identity');\nC2=undefined;new C().m();assert.sameValue(C,C2,'identity');\nC2=undefined;new C().x;assert.sameValue(C,C2,'identity');\nC2=undefined;new C().x=42;assert.sameValue(C,C2,'identity');" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){class C{constructor(){C=42;}};new C();});\nassert.throws(TypeError,function(){new (class C{constructor(){C=42;}});});\nassert.throws(TypeError,function(){class C{m(){C=42;}};new C().m();});\nassert.throws(TypeError,function(){(new (class C{m(){C=42;}})).m();});\nassert.throws(TypeError,function(){class C{get x(){C=42;}};new C().x;});\nassert.throws(TypeError,function(){(new (class C{get x(){C=42;}})).x;});\nassert.throws(TypeError,function(){class C{set x(_){C=42;}};new C().x=15;});\nassert.throws(TypeError,function(){(new (class C{set x(_){C=42;}})).x=15;});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){class C{constructor(){C=42;}};new C();});\nassert.throws(TypeError,function(){new (class C{constructor(){C=42;}});});\nassert.throws(TypeError,function(){class C{m(){C=42;}};new C().m();});\nassert.throws(TypeError,function(){new (class C{m(){C=42;}}).m();});\nassert.throws(TypeError,function(){class C{get x(){C=42;}};new C().x;});\nassert.throws(TypeError,function(){(new (class C{get x(){C=42;}})).x;});\nassert.throws(TypeError,function(){class C{set x(_){C=42;}};new C().x=1;});\nassert.throws(TypeError,function(){(new (class C{set x(_){C=42;}})).x=15;});" = none := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){class C{constructor(){C=42;}};new C();});\nassert.throws(TypeError,function(){new (class C{constructor(){C=42;}});});\nassert.throws(TypeError,function(){class C{m(){C=42;}};new C().m();});\nassert.throws(TypeError,function(){new (class C{m(){C=42;}}).m();});\nassert.throws(TypeError,function(){class C{get x(){C=42;}};new C().x;});\nassert.throws(TypeError,function(){(new (class C{get x(){C=42;}})).x;});\nassert.throws(TypeError,function(){class C{set x(_){C=42;}};new C().x=15;});\nassert.throws(TypeError,function(){(new (class C{set x(_){C=42;}})).x=15;});" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){class C{constructor(){C=42;}};new C();});\nassert.throws(TypeError,function(){new (class C{constructor(){C=42;}});});\nassert.throws(TypeError,function(){class C{m(){C=42;}};new C().m();});\nassert.throws(TypeError,function(){new (class C{m(){C=42;}}).m();});\nassert.throws(TypeError,function(){class C{get x(){C=42;}};new C().x;});\nassert.throws(TypeError,function(){(new (class C{get x(){C=42;}})).x;});\nassert.throws(TypeError,function(){class C{set x(_){C=42;}};new C().x=15;});\nassert.throws(TypeError,function(){(new (class C{set x(_){C=42;}})).x=15;});new C();" = none := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){class C{constructor(){C=42;}};new C()\n});\nassert.throws(TypeError,function(){new (class C{constructor(){C=42;}})\n});\nassert.throws(TypeError,function(){class C{m(){C=42;}};new C().m()\n});\nassert.throws(TypeError,function(){new (class C{m(){C=42;}}).m()\n});\nassert.throws(TypeError,function(){class C{get x(){C=42;}};new C().x\n});\nassert.throws(TypeError,function(){(new (class C{get x(){C=42;}})).x\n});\nassert.throws(TypeError,function(){class C{set x(_){C=42;}};new C().x=15\n});\nassert.throws(TypeError,function(){(new (class C{set x(_){C=42;}})).x=15\n});" = some true := by kernel_rfl

end JsProof.Test262.ClassInnerName.Tests

#print axioms JsProof.Test262.ClassInnerName.Form
#print axioms JsProof.Test262.ClassInnerName.Site
#print axioms JsProof.Test262.ClassInnerName.sites
#print axioms JsProof.Test262.ClassInnerName.Site.slot
#print axioms JsProof.Test262.ClassInnerName.Form.outer
#print axioms JsProof.Test262.ClassInnerName.Form.slot
#print axioms JsProof.Test262.ClassInnerName.context
#print axioms JsProof.Test262.ClassInnerName.env
#print axioms JsProof.Test262.ClassInnerName.reader
#print axioms JsProof.Test262.ClassInnerName.writer
#print axioms JsProof.Test262.ClassInnerName.privateName
#print axioms JsProof.Test262.ClassInnerName.immutable
#print axioms JsProof.Test262.ClassInnerName.deferred
#print axioms JsProof.Test262.ClassInnerName.outside
#print axioms JsProof.Test262.ClassInnerName.no_outer_C
#print axioms JsProof.Test262.ClassInnerName.reference
#print axioms JsProof.Test262.ClassInnerName.captured
#print axioms JsProof.Test262.ClassInnerName.captured_value
#print axioms JsProof.Test262.ClassInnerName.clear
#print axioms JsProof.Test262.ClassInnerName.add
#print axioms JsProof.Test262.ClassInnerName.cc
#print axioms JsProof.Test262.ClassInnerName.cm
#print axioms JsProof.Test262.ClassInnerName.cg
#print axioms JsProof.Test262.ClassInnerName.cs
#print axioms JsProof.Test262.ClassInnerName.cv
#print axioms JsProof.Test262.ClassInnerName.expression
#print axioms JsProof.Test262.ClassInnerName.Declared
#print axioms JsProof.Test262.ClassInnerName.declared
#print axioms JsProof.Test262.ClassInnerName.m
#print axioms JsProof.Test262.ClassInnerName.x
#print axioms JsProof.Test262.ClassInnerName.freshObject
#print axioms JsProof.Test262.ClassInnerName.baseProto
#print axioms JsProof.Test262.ClassInnerName.withM
#print axioms JsProof.Test262.ClassInnerName.withGet
#print axioms JsProof.Test262.ClassInnerName.full
#print axioms JsProof.Test262.ClassInnerName.backed
#print axioms JsProof.Test262.ClassInnerName.shell
#print axioms JsProof.Test262.ClassInnerName.body
#print axioms JsProof.Test262.ClassInnerName.globals
#print axioms JsProof.Test262.ClassInnerName.start
#print axioms JsProof.Test262.ClassInnerName.Created
#print axioms JsProof.Test262.ClassInnerName.created
#print axioms JsProof.Test262.ClassInnerName.initialized
#print axioms JsProof.Test262.ClassInnerName.allocated
#print axioms JsProof.Test262.ClassInnerName.filled
#print axioms JsProof.Test262.ClassInnerName.same
#print axioms JsProof.Test262.ClassInnerName.store
#print axioms JsProof.Test262.ClassInnerName.constructorBody
#print axioms JsProof.Test262.ClassInnerName.invokes
#print axioms JsProof.Test262.ClassInnerName.ConstructorStep
#print axioms JsProof.Test262.ClassInnerName.MethodStep
#print axioms JsProof.Test262.ClassInnerName.GetterStep
#print axioms JsProof.Test262.ClassInnerName.SetterStep
#print axioms JsProof.Test262.ClassInnerName.store_effect
#print axioms JsProof.Test262.ClassInnerName.k
#print axioms JsProof.Test262.ClassInnerName.c2
#print axioms JsProof.Test262.ClassInnerName.initialD
#print axioms JsProof.Test262.ClassInnerName.d1
#print axioms JsProof.Test262.ClassInnerName.r1
#print axioms JsProof.Test262.ClassInnerName.d2
#print axioms JsProof.Test262.ClassInnerName.r2
#print axioms JsProof.Test262.ClassInnerName.d3
#print axioms JsProof.Test262.ClassInnerName.r3
#print axioms JsProof.Test262.ClassInnerName.d4
#print axioms JsProof.Test262.ClassInnerName.retained
#print axioms JsProof.Test262.ClassInnerName.Declaration
#print axioms JsProof.Test262.ClassInnerName.declaration
#print axioms JsProof.Test262.ClassInnerName.initialE
#print axioms JsProof.Test262.ClassInnerName.data1
#print axioms JsProof.Test262.ClassInnerName.data2
#print axioms JsProof.Test262.ClassInnerName.data3
#print axioms JsProof.Test262.ClassInnerName.data4
#print axioms JsProof.Test262.ClassInnerName.e1
#print axioms JsProof.Test262.ClassInnerName.m1
#print axioms JsProof.Test262.ClassInnerName.e2
#print axioms JsProof.Test262.ClassInnerName.g1
#print axioms JsProof.Test262.ClassInnerName.e3
#print axioms JsProof.Test262.ClassInnerName.s1
#print axioms JsProof.Test262.ClassInnerName.e4
#print axioms JsProof.Test262.ClassInnerName.Expression
#print axioms JsProof.Test262.ClassInnerName.named
#print axioms JsProof.Test262.ClassInnerName.Assignment.value
#print axioms JsProof.Test262.ClassInnerName.Assignment.put
#print axioms JsProof.Test262.ClassInnerName.Assignment.refused
#print axioms JsProof.Test262.ClassInnerName.Assignment.single
#print axioms JsProof.Test262.ClassInnerName.Assignment.clean
#print axioms JsProof.Test262.ClassInnerName.Assignment.use
#print axioms JsProof.Test262.ClassInnerName.Assignment.call
#print axioms JsProof.Test262.ClassInnerName.Assignment.made
#print axioms JsProof.Test262.ClassInnerName.Assignment.localId
#print axioms JsProof.Test262.ClassInnerName.Assignment.Operation
#print axioms JsProof.Test262.ClassInnerName.Assignment.Rejected
#print axioms JsProof.Test262.ClassInnerName.Assignment.if_invoked
#print axioms JsProof.Test262.ClassInnerName.Assignment.uninvoked
#print axioms JsProof.Test262.ClassInnerName.Assignment.member
#print axioms JsProof.Test262.ClassInnerName.Assignment.Lookup
#print axioms JsProof.Test262.ClassInnerName.Assignment.lookup
#print axioms JsProof.Test262.ClassInnerName.Assignment.trap
#print axioms JsProof.Test262.ClassInnerName.Assignment.observe
#print axioms JsProof.Test262.ClassInnerName.Assignment.diagnostic
#print axioms JsProof.Test262.ClassInnerName.Assignment.Origin
#print axioms JsProof.Test262.ClassInnerName.Assignment.cause
#print axioms JsProof.Test262.ClassInnerName.Assignment.observed
#print axioms JsProof.Test262.ClassInnerName.Assignment.grouped
#print axioms JsProof.Test262.ClassInnerName.Assignment.Legal
#print axioms JsProof.Test262.ClassInnerName.Assignment.all
#print axioms JsProof.Test262.ClassInnerName.lex
#print axioms JsProof.Test262.ClassInnerName.Program
#print axioms JsProof.Test262.ClassInnerName.check
#print axioms JsProof.Test262.ClassInnerName.head
#print axioms JsProof.Test262.ClassInnerName.suffix
#print axioms JsProof.Test262.ClassInnerName.members
#print axioms JsProof.Test262.ClassInnerName.actions
#print axioms JsProof.Test262.ClassInnerName.prefixCode
#print axioms JsProof.Test262.ClassInnerName.positive
#print axioms JsProof.Test262.ClassInnerName.rejected
#print axioms JsProof.Test262.ClassInnerName.both
#print axioms JsProof.Test262.ClassInnerName.parse
#print axioms JsProof.Test262.ClassInnerName.assertion
#print axioms JsProof.Test262.ClassInnerName.reports
#print axioms JsProof.Test262.ClassInnerName.throws
#print axioms JsProof.Test262.ClassInnerName.approved
#print axioms JsProof.Test262.ClassInnerName.Effects
#print axioms JsProof.Test262.ClassInnerName.Observed
#print axioms JsProof.Test262.ClassInnerName.evaluated
#print axioms JsProof.Test262.ClassInnerName.Pass
#print axioms JsProof.Test262.ClassInnerName.verified
#print axioms JsProof.Test262.ClassInnerName.Pass.replay
