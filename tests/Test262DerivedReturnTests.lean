import Test262DerivedReturn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.DerivedReturn.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : choose ⟨bad,none⟩ (GeneratorMeta.num 0) = (.error .invalid,⟨bad,none⟩) := by kernel_rfl
example : choose ⟨bad,none⟩ (.object 26) = (.ok 26,⟨bad,none⟩) := by kernel_rfl
example : DerivedThis.asReference .invalid = false := by kernel_rfl
example : DerivedThis.asReference .outside = false := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return o;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp1'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return 3;}\n var exn=null;try{super(tmp(),4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,true,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,3,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(TypeError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});" = some true := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return o;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp1'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return 3;}\n var exn=null;try{super(tmp(),4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,true,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,7,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(TypeError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});" = some false := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return o;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp1'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return 3;}\n var exn=null;try{super(tmp(),4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,false,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,3,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(TypeError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});" = some false := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return\no;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp1'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return 3;}\n var exn=null;try{super(tmp(),4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,true,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,3,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(TypeError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});" = none := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return o;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp1'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return/*\n*/3;}\n var exn=null;try{super(tmp(),4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,true,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,3,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(TypeError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});" = none := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return o;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp1'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return 3;}\n var exn=null;try{super(3,4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,true,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,3,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(TypeError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});" = none := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return o;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return 3;}\n var exn=null;try{super(tmp(),4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,true,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,3,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(TypeError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});" = none := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return o;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp1'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return 3;}\n var exn=null;try{super(tmp(),4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,true,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,3,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(ReferenceError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});" = none := by kernel_rfl
example : inspect "class Base{constructor(a,b){var o=new Object();o.prp=a+b;return o;}}\nclass Subclass extends Base{constructor(a,b){\n var exn; try{this.prp1=3;}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'uninitialized');\n super(a,b);\n assert.sameValue(this.prp,a+b,'inherited?');\n assert.sameValue(this.prp1,undefined,'absent');\n assert.sameValue(this.hasOwnProperty('prp1'),false,'ownership');return this;\n}}\nvar b=new Base(1,2);\nassert.sameValue(b.prp,3,'b');\nvar s=new Subclass(2,-1);\nassert.sameValue(s.prp,1,'s');\nassert.sameValue(s.prp1,undefined,'absent?');\nassert.sameValue(s.hasOwnProperty('prp1'),false,'own?');\nclass Subclass2 extends Base{constructor(x){\n super(1,2);if(x<0)return;var called=false;\n function tmp(){called=true;return 3;}\n var exn=null;try{super(tmp(),4);}catch(e){exn=e;}\n assert.sameValue(exn instanceof ReferenceError,true,'duplicate');\n assert.sameValue(called,true,'effect');\n}}\nvar s2=new Subclass2(1);\nassert.sameValue(s2.prp,3,'s2');\nvar s3=new Subclass2(-1);\nassert.sameValue(s3.prp,3,'s3');\nassert.throws(TypeError,function(){Subclass.call(new Object(),1,2);});\nassert.throws(TypeError,function(){Base.call(new Object(),1,2);});\nclass BadSubclass extends Base{constructor(){}}\nassert.throws(ReferenceError,function(){new BadSubclass();});assert(true);" = none := by kernel_rfl

end JsProof.Test262.DerivedReturn.Tests

#print axioms JsProof.Test262.DerivedReturn.property
#print axioms JsProof.Test262.DerivedReturn.absent
#print axioms JsProof.Test262.DerivedReturn.ownKey
#print axioms JsProof.Test262.DerivedReturn.callKey
#print axioms JsProof.Test262.DerivedReturn.integer
#print axioms JsProof.Test262.DerivedReturn.Pair
#print axioms JsProof.Test262.DerivedReturn.Pair.args
#print axioms JsProof.Test262.DerivedReturn.Pair.sum
#print axioms JsProof.Test262.DerivedReturn.Pair.Exact
#print axioms JsProof.Test262.DerivedReturn.exact_pair
#print axioms JsProof.Test262.DerivedReturn.ordinary
#print axioms JsProof.Test262.DerivedReturn.replace
#print axioms JsProof.Test262.DerivedReturn.invoke
#print axioms JsProof.Test262.DerivedReturn.born
#print axioms JsProof.Test262.DerivedReturn.make
#print axioms JsProof.Test262.DerivedReturn.provisional
#print axioms JsProof.Test262.DerivedReturn.after
#print axioms JsProof.Test262.DerivedReturn.Replaced
#print axioms JsProof.Test262.DerivedReturn.replaced_iff
#print axioms JsProof.Test262.DerivedReturn.p12
#print axioms JsProof.Test262.DerivedReturn.p2m
#print axioms JsProof.Test262.DerivedReturn.p34
#print axioms JsProof.Test262.DerivedReturn.precise
#print axioms JsProof.Test262.DerivedReturn.b
#print axioms JsProof.Test262.DerivedReturn.s
#print axioms JsProof.Test262.DerivedReturn.s2
#print axioms JsProof.Test262.DerivedReturn.s3
#print axioms JsProof.Test262.DerivedReturn.begin
#print axioms JsProof.Test262.DerivedReturn.first
#print axioms JsProof.Test262.DerivedReturn.second
#print axioms JsProof.Test262.DerivedReturn.third
#print axioms JsProof.Test262.DerivedReturn.reserved
#print axioms JsProof.Test262.DerivedReturn.defined
#print axioms JsProof.Test262.DerivedReturn.base
#print axioms JsProof.Test262.DerivedReturn.sub
#print axioms JsProof.Test262.DerivedReturn.h1
#print axioms JsProof.Test262.DerivedReturn.root1
#print axioms JsProof.Test262.DerivedReturn.h2
#print axioms JsProof.Test262.DerivedReturn.h3
#print axioms JsProof.Test262.DerivedReturn.root2
#print axioms JsProof.Test262.DerivedReturn.h4
#print axioms JsProof.Test262.DerivedReturn.sub2
#print axioms JsProof.Test262.DerivedReturn.Setup
#print axioms JsProof.Test262.DerivedReturn.setup
#print axioms JsProof.Test262.DerivedReturn.Seen
#print axioms JsProof.Test262.DerivedReturn.Direct
#print axioms JsProof.Test262.DerivedReturn.direct
#print axioms JsProof.Test262.DerivedReturn.tryAssignment
#print axioms JsProof.Test262.DerivedReturn.no_put
#print axioms JsProof.Test262.DerivedReturn.Subclass
#print axioms JsProof.Test262.DerivedReturn.subclass
#print axioms JsProof.Test262.DerivedReturn.h5
#print axioms JsProof.Test262.DerivedReturn.h6
#print axioms JsProof.Test262.DerivedReturn.root3
#print axioms JsProof.Test262.DerivedReturn.h7
#print axioms JsProof.Test262.DerivedReturn.h8
#print axioms JsProof.Test262.DerivedReturn.root4
#print axioms JsProof.Test262.DerivedReturn.h9
#print axioms JsProof.Test262.DerivedReturn.called
#print axioms JsProof.Test262.DerivedReturn.cell
#print axioms JsProof.Test262.DerivedReturn.reservedLocal
#print axioms JsProof.Test262.DerivedReturn.localFalse
#print axioms JsProof.Test262.DerivedReturn.localTrue
#print axioms JsProof.Test262.DerivedReturn.tmp
#print axioms JsProof.Test262.DerivedReturn.actuals
#print axioms JsProof.Test262.DerivedReturn.callArgs
#print axioms JsProof.Test262.DerivedReturn.Branch
#print axioms JsProof.Test262.DerivedReturn.branch
#print axioms JsProof.Test262.DerivedReturn.Negative
#print axioms JsProof.Test262.DerivedReturn.Positive
#print axioms JsProof.Test262.DerivedReturn.positive
#print axioms JsProof.Test262.DerivedReturn.Early
#print axioms JsProof.Test262.DerivedReturn.early
#print axioms JsProof.Test262.DerivedReturn.classFn
#print axioms JsProof.Test262.DerivedReturn.onlyClass
#print axioms JsProof.Test262.DerivedReturn.Refused
#print axioms JsProof.Test262.DerivedReturn.refused
#print axioms JsProof.Test262.DerivedReturn.h10
#print axioms JsProof.Test262.DerivedReturn.h11
#print axioms JsProof.Test262.DerivedReturn.bad
#print axioms JsProof.Test262.DerivedReturn.choose
#print axioms JsProof.Test262.DerivedReturn.choose_object
#print axioms JsProof.Test262.DerivedReturn.choose_empty
#print axioms JsProof.Test262.DerivedReturn.choose_unbound
#print axioms JsProof.Test262.DerivedReturn.names
#print axioms JsProof.Test262.DerivedReturn.Calls
#print axioms JsProof.Test262.DerivedReturn.calls
#print axioms JsProof.Test262.DerivedReturn.lex
#print axioms JsProof.Test262.DerivedReturn.scanned
#print axioms JsProof.Test262.DerivedReturn.endAssert
#print axioms JsProof.Test262.DerivedReturn.same
#print axioms JsProof.Test262.DerivedReturn.numeric
#print axioms JsProof.Test262.DerivedReturn.bool
#print axioms JsProof.Test262.DerivedReturn.reference
#print axioms JsProof.Test262.DerivedReturn.missing
#print axioms JsProof.Test262.DerivedReturn.firstClass
#print axioms JsProof.Test262.DerivedReturn.derived
#print axioms JsProof.Test262.DerivedReturn.catchError
#print axioms JsProof.Test262.DerivedReturn.secondClass
#print axioms JsProof.Test262.DerivedReturn.instantiate
#print axioms JsProof.Test262.DerivedReturn.thirdClass
#print axioms JsProof.Test262.DerivedReturn.throws
#print axioms JsProof.Test262.DerivedReturn.refusedCall
#print axioms JsProof.Test262.DerivedReturn.Program
#print axioms JsProof.Test262.DerivedReturn.parse
#print axioms JsProof.Test262.DerivedReturn.expected
#print axioms JsProof.Test262.DerivedReturn.approved
#print axioms JsProof.Test262.DerivedReturn.approved_iff
#print axioms JsProof.Test262.DerivedReturn.Claims
#print axioms JsProof.Test262.DerivedReturn.claims
#print axioms JsProof.Test262.DerivedReturn.Observed
#print axioms JsProof.Test262.DerivedReturn.evaluated
#print axioms JsProof.Test262.DerivedReturn.Pass
#print axioms JsProof.Test262.DerivedReturn.verified
#print axioms JsProof.Test262.DerivedReturn.Pass.replay
