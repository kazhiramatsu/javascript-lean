import Test262DerivedThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.DerivedThis.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : asReference .outside = false := by kernel_rfl
example : asReference .invalid = false := by kernel_rfl
example : Probe.before Probe.fieldStarted (some 11) = none := by kernel_rfl
example : Probe.capture Probe.fieldStarted (some 11) = some (.ok 11) := by kernel_rfl
example : (run Access.localSite [.nested] Access.before).1 =
    .stopped .bindThis .duplicate := by kernel_rfl
example : (run Order.site [.nested,.mark] (Order.prior Order.beginThird)).1 =
    .stopped .arguments .duplicate := by kernel_rfl
example : (run Order.site [.mark] (Order.prior Order.beginSecond)).1 =
    .stopped .bindThis .duplicate := by kernel_rfl
example : (run Access.localSite [.method] Access.before).1 =
    .stopped .arguments .uninitialized := by kernel_rfl
example : inspect "var probeCtorThis;var thisDuringField;var thisFromProbe;var thisDuringCtor;class Base{constructor(){assert.throws(ReferenceError,probeCtorThis);}} var C=class extends Base{field=(thisDuringField=this,thisFromProbe=probeCtorThis());constructor(){probeCtorThis=()=>/*a*/this;assert.throws(ReferenceError,probeCtorThis);super();thisDuringCtor=this;}};var instance=new C();assert.sameValue(thisDuringField,instance);\nassert.sameValue(thisFromProbe,instance);\nassert.sameValue(thisDuringCtor,instance);" = some true := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = some true := by kernel_rfl
example : inspect "class Base{}(function(){class C extends Base {constructor(){var y; super();}};new C();}());assert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this.x);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super.method();super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super.method());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(1,2,Object.getPrototypeOf(this));}};new C();});(function(){class C extends Base {constructor(){{super(1,2);}}};new C();}());(function(){class C extends Base {constructor(){if(1)super();}};new C();}());class C1 extends Object{constructor(){;\"use strict\";super();}};new C1();class C2 extends Object{constructor(){;;\"use strict\";super();}};new C2();class C3 extends Object{constructor(){;;;\"use strict\";super();}};new C3();" = some true := by kernel_rfl
example : inspect "var probeCtorThis;var thisDuringField;var thisFromProbe;var thisDuringCtor;class Base{constructor(){assert.throws(TypeError,probeCtorThis);}} var C=class extends Base{field=(thisDuringField=this,thisFromProbe=probeCtorThis());constructor(){probeCtorThis=()=>/*a*/this;assert.throws(ReferenceError,probeCtorThis);super();thisDuringCtor=this;}};var instance=new C();assert.sameValue(thisDuringField,instance);\nassert.sameValue(thisFromProbe,instance);\nassert.sameValue(thisDuringCtor,instance);" = some false := by kernel_rfl
example : inspect "var probeCtorThis;var thisDuringField;var thisFromProbe;var thisDuringCtor;class Base{constructor(){assert.throws(ReferenceError,probeCtorThis);}} var C=class extends Base{field=(thisDuringField=this,thisFromProbe=probeCtorThis());constructor(){probeCtorThis=()/*\n*/=>/*a*/this;assert.throws(ReferenceError,probeCtorThis);super();thisDuringCtor=this;}};var instance=new C();assert.sameValue(thisDuringField,instance);\nassert.sameValue(thisFromProbe,instance);\nassert.sameValue(thisDuringCtor,instance);" = none := by kernel_rfl
example : inspect "var probeCtorThis;var thisDuringField;var thisFromProbe;var thisDuringCtor;class Base{constructor(){assert.throws(ReferenceError,probeCtorThis);}} var C=class extends Base{field=(thisDuringField=this,thisFromProbe=probeCtorThis());constructor(){probeCtorThis=()=>/*a*/this;assert.throws(ReferenceError,probeCtorThis);super();thisDuringCtor=this;}};var instance=new C();assert.sameValue(thisDuringField,C);\nassert.sameValue(thisFromProbe,instance);\nassert.sameValue(thisDuringCtor,instance);" = some false := by kernel_rfl
example : inspect "var probeCtorThis;var thisDuringField;var thisFromProbe;var thisDuringCtor;class Base{constructor(){assert.throws(ReferenceError,probeCtorThis);}} var C=class extends Base{field=(thisDuringField=this,thisFromProbe=this);constructor(){probeCtorThis=()=>/*a*/this;assert.throws(ReferenceError,probeCtorThis);super();thisDuringCtor=this;}};var instance=new C();assert.sameValue(thisDuringField,instance);\nassert.sameValue(thisFromProbe,instance);\nassert.sameValue(thisDuringCtor,instance);" = none := by kernel_rfl
example : inspect "var probeCtorThis;var thisDuringField;var thisFromProbe;var thisDuringCtor;class Base{constructor(){}} var C=class extends Base{field=(thisDuringField=this,thisFromProbe=probeCtorThis());constructor(){probeCtorThis=()=>/*a*/this;assert.throws(ReferenceError,probeCtorThis);super();thisDuringCtor=this;}};var instance=new C();assert.sameValue(thisDuringField,instance);\nassert.sameValue(thisFromProbe,instance);\nassert.sameValue(thisDuringCtor,instance);" = none := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,0,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = some false := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = some false := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = some false := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof TypeError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = some false := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return\n3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = none := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled\n++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = none := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = none := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;super();assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(obj,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = none := by kernel_rfl
example : inspect "var baseCalled=0;class Base{constructor(){baseCalled++;}}var fCalled=0;function f(){fCalled++;return 3;}class Subclass1 extends Base{constructor(){baseCalled=0;assert.sameValue(baseCalled,1,\"test\");var obj=this;var exn=null;baseCalled=0;fCalled=0;try{super(f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(super(),f());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,0,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");exn=null;baseCalled=0;fCalled=0;try{super(f(),super());}catch(e){exn=e;}assert.sameValue(exn instanceof ReferenceError,true,\"test\");assert.sameValue(fCalled,1,\"test\");assert.sameValue(baseCalled,1,\"test\");assert.sameValue(this,obj,\"test\");}}new Subclass1();" = none := by kernel_rfl
example : inspect "class Base{}(function(){class C extends Base {constructor(){var y; super();}};new C();}());assert.throws(TypeError,function(){class C extends Base {constructor(){super(this.x);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super.method();super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super.method());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(1,2,Object.getPrototypeOf(this));}};new C();});(function(){class C extends Base {constructor(){{super(1,2);}}};new C();}());(function(){class C extends Base {constructor(){if(1)super();}};new C();}());class C1 extends Object{constructor(){;\"use strict\";super();}};new C1();class C2 extends Object{constructor(){;;\"use strict\";super();}};new C2();class C3 extends Object{constructor(){;;;\"use strict\";super();}};new C3();" = some false := by kernel_rfl
example : inspect "class Base{}(function(){class C extends Base {constructor(){var y; super();}};new C();}());assert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this.y);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super.method();super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super.method());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(1,2,Object.getPrototypeOf(this));}};new C();});(function(){class C extends Base {constructor(){{super(1,2);}}};new C();}());(function(){class C extends Base {constructor(){if(1)super();}};new C();}());class C1 extends Object{constructor(){;\"use strict\";super();}};new C1();class C2 extends Object{constructor(){;;\"use strict\";super();}};new C2();class C3 extends Object{constructor(){;;;\"use strict\";super();}};new C3();" = none := by kernel_rfl
example : inspect "class Base{}(function(){class C extends Base {constructor(){var y; super();}};new C();}());assert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this.x);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super.method();super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super.method());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super();super();}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(1,2,Object.getPrototypeOf(this));}};new C();});(function(){class C extends Base {constructor(){{super(1,2);}}};new C();}());(function(){class C extends Base {constructor(){if(1)super();}};new C();}());class C1 extends Object{constructor(){;\"use strict\";super();}};new C1();class C2 extends Object{constructor(){;;\"use strict\";super();}};new C2();class C3 extends Object{constructor(){;;;\"use strict\";super();}};new C3();" = none := by kernel_rfl
example : inspect "class Base{}(function(){class C extends Base {constructor(){var y; super();}};new C();}());assert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this.x);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super.method();super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super.method());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(1,2,Object.getPrototypeOf(this));}};new C();});(function(){class C extends Base {constructor(){{super(1,2);}}};new C();}());(function(){class C extends Base {constructor(){if(0)super();}};new C();}());class C1 extends Object{constructor(){;\"use strict\";super();}};new C1();class C2 extends Object{constructor(){;;\"use strict\";super();}};new C2();class C3 extends Object{constructor(){;;;\"use strict\";super();}};new C3();" = none := by kernel_rfl
example : inspect "class Base{}(function(){class C extends Base {constructor(){var y; super();}};new C();}());assert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this.x);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super.method();super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super.method());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(1,2,Object.getPrototypeOf(this));}};new C();});(function(){class C extends Base {constructor(){{super(1,2);}}};new C();}());(function(){class C extends Base {constructor(){if(1)super();}};new C();}());class C1 extends Object{constructor(){;\"use-strict\";super();}};new C1();class C2 extends Object{constructor(){;;\"use strict\";super();}};new C2();class C3 extends Object{constructor(){;;;\"use strict\";super();}};new C3();" = none := by kernel_rfl
example : inspect "class Base{}(function(){class C extends Base {constructor(){var y; super();}};new C();}());assert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this.x);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super.method();super(this);}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super.method());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(super());}};new C();});\nassert.throws(ReferenceError,function(){class C extends Base {constructor(){super(1,2,Object.getPrototypeOf(this));}};new C();});(function(){class C extends Base {constructor(){{super(1,2);}}};new C();}());(function(){class C extends Base {constructor(){if(1)super();}};new C();}());class C1 extends Object{constructor(){;\"use strict\";super();}};new C1();class C2 extends Object{constructor(){;;\"use strict\";super();}};new C2();class C3 extends Object{constructor(){;;;\"use strict\";super();}};new C2();" = none := by kernel_rfl

end JsProof.Test262.DerivedThis.Tests

#print axioms JsProof.Test262.DerivedThis.Result
#print axioms JsProof.Test262.DerivedThis.Argument
#print axioms JsProof.Test262.DerivedThis.Site
#print axioms JsProof.Test262.DerivedThis.asReply
#print axioms JsProof.Test262.DerivedThis.nested
#print axioms JsProof.Test262.DerivedThis.argument
#print axioms JsProof.Test262.DerivedThis.arguments
#print axioms JsProof.Test262.DerivedThis.run
#print axioms JsProof.Test262.DerivedThis.Invoked
#print axioms JsProof.Test262.DerivedThis.run_iff
#print axioms JsProof.Test262.DerivedThis.stopped
#print axioms JsProof.Test262.DerivedThis.stopped_later
#print axioms JsProof.Test262.DerivedThis.first_error
#print axioms JsProof.Test262.DerivedThis.duplicate
#print axioms JsProof.Test262.DerivedThis.nested_duplicate
#print axioms JsProof.Test262.DerivedThis.missing
#print axioms JsProof.Test262.DerivedThis.not_ready
#print axioms JsProof.Test262.DerivedThis.Probe.callback
#print axioms JsProof.Test262.DerivedThis.Probe.fieldThis
#print axioms JsProof.Test262.DerivedThis.Probe.capturedThis
#print axioms JsProof.Test262.DerivedThis.Probe.bodyThis
#print axioms JsProof.Test262.DerivedThis.Probe.cls
#print axioms JsProof.Test262.DerivedThis.Probe.result
#print axioms JsProof.Test262.DerivedThis.Probe.fieldKey
#print axioms JsProof.Test262.DerivedThis.Probe.names
#print axioms JsProof.Test262.DerivedThis.Probe.words
#print axioms JsProof.Test262.DerivedThis.Probe.vars
#print axioms JsProof.Test262.DerivedThis.Probe.preparedBase
#print axioms JsProof.Test262.DerivedThis.Probe.prepared
#print axioms JsProof.Test262.DerivedThis.Probe.classGlobal
#print axioms JsProof.Test262.DerivedThis.Probe.declared
#print axioms JsProof.Test262.DerivedThis.Probe.arrow
#print axioms JsProof.Test262.DerivedThis.Probe.made
#print axioms JsProof.Test262.DerivedThis.Probe.readyGlobal
#print axioms JsProof.Test262.DerivedThis.Probe.ready
#print axioms JsProof.Test262.DerivedThis.Probe.Introduced
#print axioms JsProof.Test262.DerivedThis.Probe.Prepared
#print axioms JsProof.Test262.DerivedThis.Probe.layout
#print axioms JsProof.Test262.DerivedThis.Probe.capture
#print axioms JsProof.Test262.DerivedThis.Probe.capture_iff
#print axioms JsProof.Test262.DerivedThis.Probe.before
#print axioms JsProof.Test262.DerivedThis.Probe.body
#print axioms JsProof.Test262.DerivedThis.Probe.build
#print axioms JsProof.Test262.DerivedThis.Probe.fields
#print axioms JsProof.Test262.DerivedThis.Probe.initField
#print axioms JsProof.Test262.DerivedThis.Probe.elements
#print axioms JsProof.Test262.DerivedThis.Probe.ops
#print axioms JsProof.Test262.DerivedThis.Probe.allocated
#print axioms JsProof.Test262.DerivedThis.Probe.self
#print axioms JsProof.Test262.DerivedThis.Probe.fieldGlobal
#print axioms JsProof.Test262.DerivedThis.Probe.fieldStarted
#print axioms JsProof.Test262.DerivedThis.Probe.probeGlobal
#print axioms JsProof.Test262.DerivedThis.Probe.probed
#print axioms JsProof.Test262.DerivedThis.Probe.instanceObject
#print axioms JsProof.Test262.DerivedThis.Probe.initialized
#print axioms JsProof.Test262.DerivedThis.Probe.bodyGlobal
#print axioms JsProof.Test262.DerivedThis.Probe.afterBody
#print axioms JsProof.Test262.DerivedThis.Probe.finalState
#print axioms JsProof.Test262.DerivedThis.Probe.Observed
#print axioms JsProof.Test262.DerivedThis.Probe.observed
#print axioms JsProof.Test262.DerivedThis.Access.base
#print axioms JsProof.Test262.DerivedThis.Access.localClass
#print axioms JsProof.Test262.DerivedThis.Access.localSite
#print axioms JsProof.Test262.DerivedThis.Access.before
#print axioms JsProof.Test262.DerivedThis.Access.one
#print axioms JsProof.Test262.DerivedThis.Access.two
#print axioms JsProof.Test262.DerivedThis.Access.inner
#print axioms JsProof.Test262.DerivedThis.Access.Failed
#print axioms JsProof.Test262.DerivedThis.Access.Cases
#print axioms JsProof.Test262.DerivedThis.Access.cases_ok
#print axioms JsProof.Test262.DerivedThis.Access.extendsObject
#print axioms JsProof.Test262.DerivedThis.Access.site
#print axioms JsProof.Test262.DerivedThis.Access.instanceOf
#print axioms JsProof.Test262.DerivedThis.Access.c1
#print axioms JsProof.Test262.DerivedThis.Access.a
#print axioms JsProof.Test262.DerivedThis.Access.c2
#print axioms JsProof.Test262.DerivedThis.Access.b
#print axioms JsProof.Test262.DerivedThis.Access.c3
#print axioms JsProof.Test262.DerivedThis.Access.c
#print axioms JsProof.Test262.DerivedThis.Access.Built
#print axioms JsProof.Test262.DerivedThis.Access.ObjectsDone
#print axioms JsProof.Test262.DerivedThis.Access.object_cases
#print axioms JsProof.Test262.DerivedThis.asReference
#print axioms JsProof.Test262.DerivedThis.errors
#print axioms JsProof.Test262.DerivedThis.reference_iff
#print axioms JsProof.Test262.DerivedThis.Order.baseCount
#print axioms JsProof.Test262.DerivedThis.Order.fCount
#print axioms JsProof.Test262.DerivedThis.Order.f
#print axioms JsProof.Test262.DerivedThis.Order.withF
#print axioms JsProof.Test262.DerivedThis.Order.fGlobal
#print axioms JsProof.Test262.DerivedThis.Order.bindF
#print axioms JsProof.Test262.DerivedThis.Order.reserveBase
#print axioms JsProof.Test262.DerivedThis.Order.declared
#print axioms JsProof.Test262.DerivedThis.Order.initBase
#print axioms JsProof.Test262.DerivedThis.Order.counts
#print axioms JsProof.Test262.DerivedThis.Order.store
#print axioms JsProof.Test262.DerivedThis.Order.parentClass
#print axioms JsProof.Test262.DerivedThis.Order.ready
#print axioms JsProof.Test262.DerivedThis.Order.copy
#print axioms JsProof.Test262.DerivedThis.Order.Setup
#print axioms JsProof.Test262.DerivedThis.Order.setup
#print axioms JsProof.Test262.DerivedThis.Order.mark
#print axioms JsProof.Test262.DerivedThis.Order.body
#print axioms JsProof.Test262.DerivedThis.Order.site
#print axioms JsProof.Test262.DerivedThis.Order.extra
#print axioms JsProof.Test262.DerivedThis.Order.first
#print axioms JsProof.Test262.DerivedThis.Order.beginSecond
#print axioms JsProof.Test262.DerivedThis.Order.markedSecond
#print axioms JsProof.Test262.DerivedThis.Order.second
#print axioms JsProof.Test262.DerivedThis.Order.beginThird
#print axioms JsProof.Test262.DerivedThis.Order.third
#print axioms JsProof.Test262.DerivedThis.Order.beginFourth
#print axioms JsProof.Test262.DerivedThis.Order.markedFourth
#print axioms JsProof.Test262.DerivedThis.Order.fourth
#print axioms JsProof.Test262.DerivedThis.Order.prior
#print axioms JsProof.Test262.DerivedThis.Order.Reset
#print axioms JsProof.Test262.DerivedThis.Order.Reads
#print axioms JsProof.Test262.DerivedThis.Order.Trial
#print axioms JsProof.Test262.DerivedThis.Order.Observed
#print axioms JsProof.Test262.DerivedThis.Order.second_step
#print axioms JsProof.Test262.DerivedThis.Order.third_step
#print axioms JsProof.Test262.DerivedThis.Order.fourth_step
#print axioms JsProof.Test262.DerivedThis.Order.observed
#print axioms JsProof.Test262.DerivedThis.lex
#print axioms JsProof.Test262.DerivedThis.Trial
#print axioms JsProof.Test262.DerivedThis.Program
#print axioms JsProof.Test262.DerivedThis.Read.Reader
#print axioms JsProof.Test262.DerivedThis.Read.assertThrows
#print axioms JsProof.Test262.DerivedThis.Read.same
#print axioms JsProof.Test262.DerivedThis.Read.referror
#print axioms JsProof.Test262.DerivedThis.Read.ctor
#print axioms JsProof.Test262.DerivedThis.Read.base
#print axioms JsProof.Test262.DerivedThis.Read.superArgs
#print axioms JsProof.Test262.DerivedThis.Read.construct
#print axioms JsProof.Test262.DerivedThis.Read.probe
#print axioms JsProof.Test262.DerivedThis.Read.endpoint
#print axioms JsProof.Test262.DerivedThis.Read.fieldProgram
#print axioms JsProof.Test262.DerivedThis.Read.message
#print axioms JsProof.Test262.DerivedThis.Read.count
#print axioms JsProof.Test262.DerivedThis.Read.caught
#print axioms JsProof.Test262.DerivedThis.Read.zero
#print axioms JsProof.Test262.DerivedThis.Read.trial
#print axioms JsProof.Test262.DerivedThis.Read.bump
#print axioms JsProof.Test262.DerivedThis.Read.orderProgram
#print axioms JsProof.Test262.DerivedThis.Read.localScope
#print axioms JsProof.Test262.DerivedThis.Read.callLocal
#print axioms JsProof.Test262.DerivedThis.Read.iife
#print axioms JsProof.Test262.DerivedThis.Read.endIife
#print axioms JsProof.Test262.DerivedThis.Read.early
#print axioms JsProof.Test262.DerivedThis.Read.semis
#print axioms JsProof.Test262.DerivedThis.Read.objectClass
#print axioms JsProof.Test262.DerivedThis.Read.accessProgram
#print axioms JsProof.Test262.DerivedThis.parse
#print axioms JsProof.Test262.DerivedThis.observations
#print axioms JsProof.Test262.DerivedThis.trials
#print axioms JsProof.Test262.DerivedThis.errorsSeen
#print axioms JsProof.Test262.DerivedThis.Claims
#print axioms JsProof.Test262.DerivedThis.approved
#print axioms JsProof.Test262.DerivedThis.approved_iff
#print axioms JsProof.Test262.DerivedThis.Effects
#print axioms JsProof.Test262.DerivedThis.effects
#print axioms JsProof.Test262.DerivedThis.Counts
#print axioms JsProof.Test262.DerivedThis.Matches
#print axioms JsProof.Test262.DerivedThis.matched
#print axioms JsProof.Test262.DerivedThis.Observed
#print axioms JsProof.Test262.DerivedThis.evaluated
#print axioms JsProof.Test262.DerivedThis.Pass
#print axioms JsProof.Test262.DerivedThis.verified
#print axioms JsProof.Test262.DerivedThis.Pass.replay
