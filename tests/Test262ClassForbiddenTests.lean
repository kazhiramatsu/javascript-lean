import Test262ClassForbiddenFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.Restricted.Program.check
#print axioms JsProof.Test262.Classes.Restricted.Program.Success
#print axioms JsProof.Test262.Classes.Restricted.Pass
#print axioms JsProof.Test262.Classes.Restricted.parse
#print axioms JsProof.Test262.Classes.Restricted.lexAll
#print axioms JsProof.Test262.Classes.Restricted.Own.Allowed
#print axioms JsProof.Test262.Classes.Restricted.Indirect.execute
#print axioms JsProof.Test262.Classes.Restricted.Entered
#print axioms JsProof.Test262.Classes.Restricted.Finished
#print axioms JsProof.Test262.Classes.Restricted.Lex.scan_sound
#print axioms JsProof.Test262.Classes.Restricted.Lex.Scanned.unique
#print axioms JsProof.Test262.Classes.Restricted.scanned
#print axioms JsProof.Test262.Classes.Restricted.indirect_strict
#print axioms JsProof.Test262.Classes.Restricted.fresh_binding
#print axioms JsProof.Test262.Classes.Restricted.parsed
#print axioms JsProof.Test262.Classes.Restricted.Own.standard
#print axioms JsProof.Test262.Classes.Restricted.Indirect.standard
#print axioms JsProof.Test262.Classes.Restricted.Indirect.preserves
#print axioms JsProof.Test262.Classes.Restricted.Indirect.no_leak
#print axioms JsProof.Test262.Classes.Restricted.Own.written
#print axioms JsProof.Test262.Classes.Restricted.Indirect.correct
#print axioms JsProof.Test262.Classes.Restricted.Method.not_own
#print axioms JsProof.Test262.Classes.Restricted.enters_iff
#print axioms JsProof.Test262.Classes.Restricted.Program.finished
#print axioms JsProof.Test262.Classes.Restricted.Program.success
#print axioms JsProof.Test262.Classes.Restricted.pass
#print axioms JsProof.Test262.Classes.Restricted.alternative_allowed
#print axioms JsProof.Test262.Classes.Restricted.alternative_strict
#print axioms JsProof.Test262.Classes.Restricted.Indirect.detect
#print axioms JsProof.Test262.Classes.Restricted.Indirect.uniform_iff
#print axioms JsProof.Test262.Classes.Restricted.Indirect.counterexample
#print axioms JsProof.Test262.Classes.Restricted.Program.sloppy_iff
#print axioms JsProof.Test262.Classes.Restricted.Program.standard
#print axioms JsProof.Test262.Classes.Restricted.Program.strict_host

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "var count=0;class Group{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}}Group.prototype.view();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var count=0;var obj={view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}};obj.view();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var count=0;var obj={*view(){assert.sameValue(this.view.hasOwnProperty(\"arguments\"),false);count++;}};obj.view().next().value;assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var count=9;var Group=class{static *view(){assert.sameValue(this.view.hasOwnProperty(\"arguments\"),false);count++;}};Group.view().next();assert.sameValue(count,10);" = true := by kernel_rfl
example : accepted "var count=9007199254740990;class Group{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}}Group.prototype.view();assert.sameValue(count,9007199254740991);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var Group=class{*view(){let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};Group.prototype.view().next().value;assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;class Group{static *view(){let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{value:7});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}}Group.view().next();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){'use strict';let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&false){Object.defineProperty(work,\"caller\",{});}  var answer=work();  if(desc&&desc.configurable&&false){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{value:7});}  var answer=work();  if(desc&&desc.configurable&&false){assert.sameValue(answer,4);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"\\u0063aller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7;}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer /* ok */ !== absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var count=0;class Group{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),true);count++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;var obj={view(){\"use strict\";assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}};obj.view();assert.sameValue(count,0);" = false := by kernel_rfl
example : accepted "var count=0;class Group{*view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var Group=class{static *view(){let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};Group.view().next();assert.sameValue(count,2);" = false := by kernel_rfl

-- Absent in a stock realm, but a permitted ordinary extension exposes a failed assertion.
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;class Group{view(){let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,6);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;class Group{view(){let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&false){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;class Group{view(){let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{value:7});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,1);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "var count=0;class Group{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count\n++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;class Group{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count/*\u2028*/++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer! ==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")??work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&=true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;class Group{static prototype(){assert.sameValue(this.prototype.hasOwnProperty(\"caller\"),false);count++;}}Group.prototype();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;class Group{*constructor(){assert.sameValue(this.constructor.hasOwnProperty(\"caller\"),false);count++;}}Group.prototype.constructor().next();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;class count{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}}count.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var desc=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var absent=Symbol();function work(){return\nwork.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return/*\u2028*/work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return/*\n*/7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use\\x20strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&answer.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.arguments:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(absent,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(desc,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==work){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();answer=absent;  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent={};function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;class Group{view(){assert.sameValue(this.other.hasOwnProperty(\"caller\"),false);count++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;class Group{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}}Group.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;var Object=class{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}};Object.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var Symbol=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}Symbol++;}};obj.view();assert.sameValue(Symbol,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var obj={view(){\"use strict\";let absent=Object.getOwnPropertyDescriptor(work,\"caller\");  if(absent&&absent.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(absent&&absent.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function count(){return count.hasOwnProperty(\"caller\")?count.caller:absent;}var count=0;var obj={view(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(count,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(count,\"caller\",{get(){return 7}});}  var answer=count();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,this.view);}count++;}};obj.view();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;class Group{view(){assert.sameValue(this.view.hasOwnProperty(\"caller\"),false);count++;}}Group.prototype.view();assert.sameValue(count,1);unseen();" = false := by kernel_rfl
example : accepted "var count=0;class Group{view(){assert.sameValue(this.view.hasOwnProperty(\"name\"),false);count++;}}Group.prototype.view();assert.sameValue(count,1);" = false := by kernel_rfl


def changeScript (change : Change) (test : Nat) : Indirect :=
  ⟨⟨"token","receiver"⟩,"descriptor","result",true,change,true,test⟩

theorem redefinedGetter :
    ((changeScript (.getter 14) 14).execute alternative).after =
      .present .accessor true (.number 14) := by kernel_rfl

theorem redefinedData :
    ((changeScript (.value 0) 0).execute (.present .accessor true .other)).after =
      .present .data true (.number 0) := by kernel_rfl

theorem unmodified :
    ((changeScript (.getter 14) 14).execute (.present .data false .other)).after =
      .present .data false .other := by kernel_rfl

theorem fragile :
    ¬((changeScript (.getter 14) 15).execute alternative).Passed 15 :=
  Indirect.counterexample (b := changeScript (.getter 14) 15) (by kernel_rfl)

theorem ordinary :
    ((changeScript (.getter 14) 15).execute .absent).Passed 15 := by
  constructor <;> intro bad <;> cases bad

#print axioms JsProof.Test262.Classes.Restricted.Tests.redefinedGetter
#print axioms JsProof.Test262.Classes.Restricted.Tests.redefinedData
#print axioms JsProof.Test262.Classes.Restricted.Tests.unmodified
#print axioms JsProof.Test262.Classes.Restricted.Tests.fragile
#print axioms JsProof.Test262.Classes.Restricted.Tests.ordinary

end Tests
end JsProof.Test262.Classes.Restricted
