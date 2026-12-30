import Test262SmClassOverwrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmClassOverwrite.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "{var result=2;class a{['constructor'](){result+=2;};constructor(){result+=3;}}var aInst=new a();assert.sameValue(result,5);aInst.constructor();assert.sameValue(result,7);class b{constructor(){result+=3;}['constructor'](){result+=2;};}var bInst=new b();assert.sameValue(result,10);bInst.constructor();assert.sameValue(result,12);class c{constructor(){}get method(){result+=7}method(){result+=1}}new c().method();assert.sameValue(result,13);class d{constructor(){}method(){throw 'bad'}get method(){result+=4}}new d().method;assert.sameValue(result,17);class e{constructor(){}set method(v){throw 'bad'}get method(){result+=8}}new e().method;assert.sameValue(result,25);class f{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}}new f().method();assert.sameValue(result,30);}{var result=4;let a=class{['constructor'](){result+=2;};constructor(){result+=3;}};var aInst=new a();assert.sameValue(result,7);aInst.constructor();assert.sameValue(result,9);let b=class{constructor(){result+=3;}['constructor'](){result+=2;};};var bInst=new b();assert.sameValue(result,12);bInst.constructor();assert.sameValue(result,14);let c=class{constructor(){}get method(){result+=7}method(){result+=1}};new c().method();assert.sameValue(result,15);let d=class{constructor(){}method(){throw 'bad'}get method(){result+=4}};new d().method;assert.sameValue(result,19);let e=class{constructor(){}set method(v){throw 'bad'}get method(){result+=8}};new e().method;assert.sameValue(result,27);let f=class{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}};new f().method();assert.sameValue(result,32);}" = some true := by kernel_rfl
example : inspect "{var result=2;class a{['constructor'](){result+=2;};constructor(){result+=3;}}var aInst=new a();assert.sameValue(result,6);aInst.constructor();assert.sameValue(result,7);class b{constructor(){result+=3;}['constructor'](){result+=2;};}var bInst=new b();assert.sameValue(result,10);bInst.constructor();assert.sameValue(result,12);class c{constructor(){}get method(){result+=7}method(){result+=1}}new c().method();assert.sameValue(result,13);class d{constructor(){}method(){throw 'bad'}get method(){result+=4}}new d().method;assert.sameValue(result,17);class e{constructor(){}set method(v){throw 'bad'}get method(){result+=8}}new e().method;assert.sameValue(result,25);class f{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}}new f().method();assert.sameValue(result,30);}{var result=4;let a=class{['constructor'](){result+=2;};constructor(){result+=3;}};var aInst=new a();assert.sameValue(result,7);aInst.constructor();assert.sameValue(result,9);let b=class{constructor(){result+=3;}['constructor'](){result+=2;};};var bInst=new b();assert.sameValue(result,12);bInst.constructor();assert.sameValue(result,14);let c=class{constructor(){}get method(){result+=7}method(){result+=1}};new c().method();assert.sameValue(result,15);let d=class{constructor(){}method(){throw 'bad'}get method(){result+=4}};new d().method;assert.sameValue(result,19);let e=class{constructor(){}set method(v){throw 'bad'}get method(){result+=8}};new e().method;assert.sameValue(result,27);let f=class{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}};new f().method();assert.sameValue(result,32);}" = some false := by kernel_rfl
example : inspect "{var result=2;class a{['constructor'](){result+=2;};constructor(){result+=3;}}var aInst=new a();assert.sameValue(result,5);aInst.constructor();assert.sameValue(result,7);class b{constructor(){result+=3;}['constructor'](){result+=2;};}var bInst=new b();assert.sameValue(result,10);bInst.constructor();assert.sameValue(result,12);class c{constructor(){}get method(){result+=7}method(){result+=1}}new c().method();assert.sameValue(result,13);class d{constructor(){}method(){throw 'bad'}get method(){result+=4}}new d().method;assert.sameValue(result,17);class e{constructor(){}set method(v){throw 'bad'}get method(){result+=8}}new e().method;assert.sameValue(result,25);class f{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 4\")}}new f().method();assert.sameValue(result,30);}{var result=4;let a=class{['constructor'](){result+=2;};constructor(){result+=3;}};var aInst=new a();assert.sameValue(result,7);aInst.constructor();assert.sameValue(result,9);let b=class{constructor(){result+=3;}['constructor'](){result+=2;};};var bInst=new b();assert.sameValue(result,12);bInst.constructor();assert.sameValue(result,14);let c=class{constructor(){}get method(){result+=7}method(){result+=1}};new c().method();assert.sameValue(result,15);let d=class{constructor(){}method(){throw 'bad'}get method(){result+=4}};new d().method;assert.sameValue(result,19);let e=class{constructor(){}set method(v){throw 'bad'}get method(){result+=8}};new e().method;assert.sameValue(result,27);let f=class{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}};new f().method();assert.sameValue(result,32);}" = some false := by kernel_rfl
example : inspect "{var result=2;class a{['constructor'](){result+=2;};constructor(){result+=3;}}var aInst=new a();assert.sameValue(result,5);aInst.constructor();assert.sameValue(result,7);class b{constructor(){result+=3;}['constructor'](){result+=2;};}var bInst=new b();assert.sameValue(result,10);bInst.constructor();assert.sameValue(result,12);class c{constructor(){}get method(){result+=7}method(){result+=1}}new c().method();assert.sameValue(result,13);class d{constructor(){}method(){throw 'bad'}get method(){result+=4}}new d().method;assert.sameValue(result,17);class e{constructor(){}set method(v){throw 'bad'}get method(){result+=8}}new e().method;assert.sameValue(result,25);class f{constructor(){}method(){throw 'stale'}get method(){return new Function(\"x += 5\")}}new f().method();assert.sameValue(result,30);}{var result=4;let a=class{['constructor'](){result+=2;};constructor(){result+=3;}};var aInst=new a();assert.sameValue(result,7);aInst.constructor();assert.sameValue(result,9);let b=class{constructor(){result+=3;}['constructor'](){result+=2;};};var bInst=new b();assert.sameValue(result,12);bInst.constructor();assert.sameValue(result,14);let c=class{constructor(){}get method(){result+=7}method(){result+=1}};new c().method();assert.sameValue(result,15);let d=class{constructor(){}method(){throw 'bad'}get method(){result+=4}};new d().method;assert.sameValue(result,19);let e=class{constructor(){}set method(v){throw 'bad'}get method(){result+=8}};new e().method;assert.sameValue(result,27);let f=class{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}};new f().method();assert.sameValue(result,32);}" = none := by kernel_rfl
example : inspect "{var result=2;class a{['constructor'](){result+=2;};constructor(){result+=3;}}var aInst=new a();assert.sameValue(result,5);aInst.constructor();assert.sameValue(result,7);class b{constructor(){result+=3;}['constructor'](){result+=2;};}var bInst=new b();assert.sameValue(result,10);bInst.constructor();assert.sameValue(result,12);class c{constructor(){}get method(){result+=7}method(){result+=1}}new c().method();assert.sameValue(result,13);class d{constructor(){}method(){throw 'bad'}get method(){throw 'wrong'}}new d().method;assert.sameValue(result,17);class e{constructor(){}set method(v){throw 'bad'}get method(){result+=8}}new e().method;assert.sameValue(result,25);class f{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}}new f().method();assert.sameValue(result,30);}{var result=4;let a=class{['constructor'](){result+=2;};constructor(){result+=3;}};var aInst=new a();assert.sameValue(result,7);aInst.constructor();assert.sameValue(result,9);let b=class{constructor(){result+=3;}['constructor'](){result+=2;};};var bInst=new b();assert.sameValue(result,12);bInst.constructor();assert.sameValue(result,14);let c=class{constructor(){}get method(){result+=7}method(){result+=1}};new c().method();assert.sameValue(result,15);let d=class{constructor(){}method(){throw 'bad'}get method(){result+=4}};new d().method;assert.sameValue(result,19);let e=class{constructor(){}set method(v){throw 'bad'}get method(){result+=8}};new e().method;assert.sameValue(result,27);let f=class{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}};new f().method();assert.sameValue(result,32);}" = some false := by kernel_rfl
example : inspect "{var result=2;class a{constructor(){result+=2;};constructor(){result+=3;}}var aInst=new a();assert.sameValue(result,5);aInst.constructor();assert.sameValue(result,7);class b{constructor(){result+=3;}['constructor'](){result+=2;};}var bInst=new b();assert.sameValue(result,10);bInst.constructor();assert.sameValue(result,12);class c{constructor(){}get method(){result+=7}method(){result+=1}}new c().method();assert.sameValue(result,13);class d{constructor(){}method(){throw 'bad'}get method(){result+=4}}new d().method;assert.sameValue(result,17);class e{constructor(){}set method(v){throw 'bad'}get method(){result+=8}}new e().method;assert.sameValue(result,25);class f{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}}new f().method();assert.sameValue(result,30);}{var result=4;let a=class{['constructor'](){result+=2;};constructor(){result+=3;}};var aInst=new a();assert.sameValue(result,7);aInst.constructor();assert.sameValue(result,9);let b=class{constructor(){result+=3;}['constructor'](){result+=2;};};var bInst=new b();assert.sameValue(result,12);bInst.constructor();assert.sameValue(result,14);let c=class{constructor(){}get method(){result+=7}method(){result+=1}};new c().method();assert.sameValue(result,15);let d=class{constructor(){}method(){throw 'bad'}get method(){result+=4}};new d().method;assert.sameValue(result,19);let e=class{constructor(){}set method(v){throw 'bad'}get method(){result+=8}};new e().method;assert.sameValue(result,27);let f=class{constructor(){}method(){throw 'stale'}get method(){return new Function(\"result += 5\")}};new f().method();assert.sameValue(result,32);}" = none := by kernel_rfl

end JsProof.Test262.SmClassOverwrite.Tests

#print axioms JsProof.Test262.SmClassOverwrite.lex
#print axioms JsProof.Test262.SmClassOverwrite.piece
#print axioms JsProof.Test262.SmClassOverwrite.scheme
#print axioms JsProof.Test262.SmClassOverwrite.Effect
#print axioms JsProof.Test262.SmClassOverwrite.Method
#print axioms JsProof.Test262.SmClassOverwrite.Class
#print axioms JsProof.Test262.SmClassOverwrite.Action
#print axioms JsProof.Test262.SmClassOverwrite.Block
#print axioms JsProof.Test262.SmClassOverwrite.Program
#print axioms JsProof.Test262.SmClassOverwrite.increase
#print axioms JsProof.Test262.SmClassOverwrite.compile
#print axioms JsProof.Test262.SmClassOverwrite.Dynamic
#print axioms JsProof.Test262.SmClassOverwrite.compile_iff
#print axioms JsProof.Test262.SmClassOverwrite.effect
#print axioms JsProof.Test262.SmClassOverwrite.method
#print axioms JsProof.Test262.SmClassOverwrite.canConstruct
#print axioms JsProof.Test262.SmClassOverwrite.elements
#print axioms JsProof.Test262.SmClassOverwrite.check
#print axioms JsProof.Test262.SmClassOverwrite.action
#print axioms JsProof.Test262.SmClassOverwrite.row
#print axioms JsProof.Test262.SmClassOverwrite.items
#print axioms JsProof.Test262.SmClassOverwrite.block
#print axioms JsProof.Test262.SmClassOverwrite.parse
#print axioms JsProof.Test262.SmClassOverwrite.Slot
#print axioms JsProof.Test262.SmClassOverwrite.Memory
#print axioms JsProof.Test262.SmClassOverwrite.World
#print axioms JsProof.Test262.SmClassOverwrite.start
#print axioms JsProof.Test262.SmClassOverwrite.register
#print axioms JsProof.Test262.SmClassOverwrite.lookup
#print axioms JsProof.Test262.SmClassOverwrite.find
#print axioms JsProof.Test262.SmClassOverwrite.registered
#print axioms JsProof.Test262.SmClassOverwrite.Method.meta
#print axioms JsProof.Test262.SmClassOverwrite.Method.fn
#print axioms JsProof.Test262.SmClassOverwrite.Method.key
#print axioms JsProof.Test262.SmClassOverwrite.Method.form
#print axioms JsProof.Test262.SmClassOverwrite.pair
#print axioms JsProof.Test262.SmClassOverwrite.pair_nodes
#print axioms JsProof.Test262.SmClassOverwrite.place
#print axioms JsProof.Test262.SmClassOverwrite.Placed
#print axioms JsProof.Test262.SmClassOverwrite.place_iff
#print axioms JsProof.Test262.SmClassOverwrite.placeAll
#print axioms JsProof.Test262.SmClassOverwrite.PlacedAll
#print axioms JsProof.Test262.SmClassOverwrite.placeAll_iff
#print axioms JsProof.Test262.SmClassOverwrite.replaces
#print axioms JsProof.Test262.SmClassOverwrite.switches
#print axioms JsProof.Test262.SmClassOverwrite.merges
#print axioms JsProof.Test262.SmClassOverwrite.add
#print axioms JsProof.Test262.SmClassOverwrite.reset
#print axioms JsProof.Test262.SmClassOverwrite.exact_add
#print axioms JsProof.Test262.SmClassOverwrite.failed
#print axioms JsProof.Test262.SmClassOverwrite.eval
#print axioms JsProof.Test262.SmClassOverwrite.call
#print axioms JsProof.Test262.SmClassOverwrite.called
#print axioms JsProof.Test262.SmClassOverwrite.compiled
#print axioms JsProof.Test262.SmClassOverwrite.raises
#print axioms JsProof.Test262.SmClassOverwrite.body
#print axioms JsProof.Test262.SmClassOverwrite.construct
#print axioms JsProof.Test262.SmClassOverwrite.Constructed
#print axioms JsProof.Test262.SmClassOverwrite.construct_iff
#print axioms JsProof.Test262.SmClassOverwrite.sameResult
#print axioms JsProof.Test262.SmClassOverwrite.Matches
#print axioms JsProof.Test262.SmClassOverwrite.sameResult_iff
#print axioms JsProof.Test262.SmClassOverwrite.before
#print axioms JsProof.Test262.SmClassOverwrite.target
#print axioms JsProof.Test262.SmClassOverwrite.apply
#print axioms JsProof.Test262.SmClassOverwrite.Applied
#print axioms JsProof.Test262.SmClassOverwrite.apply_iff
#print axioms JsProof.Test262.SmClassOverwrite.step
#print axioms JsProof.Test262.SmClassOverwrite.Step
#print axioms JsProof.Test262.SmClassOverwrite.step_iff
#print axioms JsProof.Test262.SmClassOverwrite.intermediate
#print axioms JsProof.Test262.SmClassOverwrite.data
#print axioms JsProof.Test262.SmClassOverwrite.accessor
#print axioms JsProof.Test262.SmClassOverwrite.returns_function
#print axioms JsProof.Test262.SmClassOverwrite.throws
#print axioms JsProof.Test262.SmClassOverwrite.drive
#print axioms JsProof.Test262.SmClassOverwrite.Drove
#print axioms JsProof.Test262.SmClassOverwrite.drive_iff
#print axioms JsProof.Test262.SmClassOverwrite.Step.checked
#print axioms JsProof.Test262.SmClassOverwrite.execute
#print axioms JsProof.Test262.SmClassOverwrite.Runs
#print axioms JsProof.Test262.SmClassOverwrite.approved
#print axioms JsProof.Test262.SmClassOverwrite.completed
#print axioms JsProof.Test262.SmClassOverwrite.approved_iff
#print axioms JsProof.Test262.SmClassOverwrite.Pass
#print axioms JsProof.Test262.SmClassOverwrite.verified
#print axioms JsProof.Test262.SmClassOverwrite.Pass.replay
