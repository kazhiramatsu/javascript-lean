import Test262KeyedConstructor
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedConstructor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.Constructor.perform_iff
#print axioms JsProof.Objects.Keyed.Constructor.tick_iff
#print axioms JsProof.Objects.Keyed.Constructor.run_sound
#print axioms JsProof.Objects.Keyed.Constructor.Runs.complete
#print axioms JsProof.Objects.Keyed.Constructor.Runs.unique
#print axioms JsProof.Objects.Keyed.Constructor.noSource
#print axioms JsProof.Objects.Keyed.Constructor.adderPrimitive
#print axioms JsProof.Objects.Keyed.Constructor.nextFailure
#print axioms JsProof.Objects.Keyed.Constructor.doneFailure
#print axioms JsProof.Objects.Keyed.Constructor.valueFailure
#print axioms JsProof.Objects.Keyed.Constructor.invalidEntry
#print axioms JsProof.Objects.Keyed.Constructor.firstFailure
#print axioms JsProof.Objects.Keyed.Constructor.secondFailure
#print axioms JsProof.Objects.Keyed.Constructor.addFailure

#print axioms JsProof.Objects.Keyed.Constructor.closePreserves
#print axioms JsProof.Objects.Keyed.Constructor.closeCall
#print axioms JsProof.Objects.Keyed.Constructor.closePriority
#print axioms JsProof.Test262.KeyedConstructor.lexAll
#print axioms JsProof.Test262.KeyedConstructor.parse
#print axioms JsProof.Test262.KeyedConstructor.Program.both
#print axioms JsProof.Test262.KeyedConstructor.Program.helpers
#print axioms JsProof.Test262.KeyedConstructor.patched_iff
#print axioms JsProof.Test262.KeyedConstructor.installed
#print axioms JsProof.Test262.KeyedConstructor.built
#print axioms JsProof.Test262.KeyedConstructor.counter
#print axioms JsProof.Test262.KeyedConstructor.raised
#print axioms JsProof.Test262.KeyedConstructor.secondPull
#print axioms JsProof.Test262.KeyedConstructor.add_executes
#print axioms JsProof.Test262.KeyedConstructor.add_preserves
#print axioms JsProof.Test262.KeyedConstructor.wrongReceiver
#print axioms JsProof.Test262.KeyedConstructor.observe_sound
#print axioms JsProof.Test262.KeyedConstructor.test_sound
#print axioms JsProof.Test262.KeyedConstructor.step_sound
#print axioms JsProof.Test262.KeyedConstructor.Tested.count
#print axioms JsProof.Test262.KeyedConstructor.Tested.history
#print axioms JsProof.Test262.KeyedConstructor.steps_sound
#print axioms JsProof.Test262.KeyedConstructor.accept_sound
#print axioms JsProof.Test262.KeyedConstructor.separate
#print axioms JsProof.Test262.KeyedConstructor.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

def observed (source : String) : Option (List Observation) := do
  let .ok ts := lexAll source | none
  let p ← parse ts
  return (← p.run).history.reverse

theorem closeOnAddTrace : observed "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){count+=1;}};};WeakMap.prototype.set=function(){throw new Error();}\nassert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" =
    some [⟨.add,.error,1,1,1⟩] := by kernel_rfl

theorem keepPriorTrace : observed "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){throw new TypeError('other');}};};WeakMap.prototype.set=function(){throw new Error();}\nassert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,0,'count');" =
    some [⟨.add,.error,1,1,0⟩] := by kernel_rfl

theorem closeOnGet0Trace : observed "var count=0;var item=['beta','beta'];Object.defineProperty(item,0,{get:function(){throw new Error();}});var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:item,done:false};},return:function(){count+=1;}};};assert.throws(Error,function(){new Map(iterable);});assert.sameValue(count,1,'count');" =
    some [⟨.first,.error,1,1,1⟩] := by kernel_rfl

theorem closeOnGet1Trace : observed "var count=0;var item=['beta','beta'];Object.defineProperty(item,1,{get:function(){throw new Error();}});var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:item,done:false};},return:function(){count+=1;}};};assert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" =
    some [⟨.second,.error,1,1,1⟩] := by kernel_rfl

theorem noCloseOnNextTrace : observed "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){throw new Error();},return:function(){count+=1;}};};assert.throws(Error,function(){new WeakSet(iterable);});assert.sameValue(count,0,'count');" =
    some [⟨.advance,.error,1,0,0⟩] := by kernel_rfl

theorem noCloseOnValueTrace : observed "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {get value(){throw new Error();},done:false};},return:function(){count+=1;}};};assert.throws(Error,function(){new Set(iterable);});assert.sameValue(count,0,'count');" =
    some [⟨.value,.error,1,0,0⟩] := by kernel_rfl

theorem undefinedMethodTrace : observed "var iterable={[Symbol.iterator]:undefined};assert.throws(TypeError,function(){new WeakSet(iterable);});" =
    some [⟨.iteratorGet,.type,0,0,0⟩] := by kernel_rfl

theorem countContinuesTrace : observed "var count=0;var nextItem;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:nextItem,done:false};},return:function(){count++;}};};nextItem=false;assert.throws(TypeError,function(){new Map(iterable);});assert.sameValue(count,1,'count');nextItem=Symbol.for('key');assert.throws(TypeError,function(){new WeakMap(iterable);});assert.sameValue(count,2,'count');" =
    some [⟨.notPair,.type,1,1,1⟩,⟨.notPair,.type,1,1,2⟩] := by kernel_rfl

theorem closeOnAdd : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){count+=1;}};};WeakMap.prototype.set=function(){throw new Error();}\nassert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" Program.both = true :=
  by kernel_rfl

theorem keepPrior : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){throw new TypeError('other');}};};WeakMap.prototype.set=function(){throw new Error();}\nassert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,0,'count');" Program.both = true :=
  by kernel_rfl

theorem keepPriorWrong : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){throw new TypeError('other');}};};WeakMap.prototype.set=function(){throw new Error();}\nassert.throws(TypeError,function(){new WeakMap(iterable);});assert.sameValue(count,0,'count');" Program.both = false :=
  by kernel_rfl

theorem closeOnGet0 : accepted "var count=0;var item=['beta','beta'];Object.defineProperty(item,0,{get:function(){throw new Error();}});var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:item,done:false};},return:function(){count+=1;}};};assert.throws(Error,function(){new Map(iterable);});assert.sameValue(count,1,'count');" Program.both = true :=
  by kernel_rfl

theorem closeOnGet1 : accepted "var count=0;var item=['beta','beta'];Object.defineProperty(item,1,{get:function(){throw new Error();}});var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:item,done:false};},return:function(){count+=1;}};};assert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" Program.both = true :=
  by kernel_rfl

theorem noCloseOnNext : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){throw new Error();},return:function(){count+=1;}};};assert.throws(Error,function(){new WeakSet(iterable);});assert.sameValue(count,0,'count');" Program.both = true :=
  by kernel_rfl

theorem noCloseOnValue : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {get value(){throw new Error();},done:false};},return:function(){count+=1;}};};assert.throws(Error,function(){new Set(iterable);});assert.sameValue(count,0,'count');" Program.both = true :=
  by kernel_rfl

theorem wrongCloseOnValue : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {get value(){throw new Error();},done:false};},return:function(){count+=1;}};};assert.throws(Error,function(){new Map(iterable);});assert.sameValue(count,1,'count');" Program.both = false :=
  by kernel_rfl

theorem primitiveWeak : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:4,done:false};},return:function(){count+=1;}};};assert.throws(TypeError,function(){new WeakSet(iterable);});assert.sameValue(count,1,'count');" Program.both = true :=
  by kernel_rfl

theorem weakRegistered : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:Symbol.for('c'),done:false};},return:function(){count+=1;}};};assert.throws(TypeError,function(){new WeakSet(iterable);});assert.sameValue(count,1,'count');" Program.both = true :=
  by kernel_rfl

theorem validNotThrow : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:Symbol('c'),done:false};},return:function(){count+=1;}};};assert.throws(TypeError,function(){new WeakSet(iterable);});assert.sameValue(count,1,'count');" Program.both = false :=
  by kernel_rfl

theorem errorsAreExact : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){throw new Error();},return:function(){count+=1;}};};assert.throws(Test262Error,function(){new WeakMap(iterable);});assert.sameValue(count,0,'count');" Program.both = false :=
  by kernel_rfl

theorem userError : accepted "var iterable={};function MyError(){}iterable[Symbol.iterator]=function(){return {next:function(){throw new MyError();}};};assert.throws(MyError,function(){new Map(iterable);});" Program.both = true :=
  by kernel_rfl

theorem undeclared : accepted "var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){throw new MyError();}};};assert.throws(MyError,function(){new Map(iterable);});" Program.both = false :=
  by kernel_rfl

theorem noMethod : accepted "assert.throws(TypeError,function(){new Map({});});" Program.both = true :=
  by kernel_rfl

theorem undefinedMethod : accepted "var iterable={[Symbol.iterator]:undefined};assert.throws(TypeError,function(){new WeakSet(iterable);});" Program.both = true :=
  by kernel_rfl

theorem countContinues : accepted "var count=0;var nextItem;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:nextItem,done:false};},return:function(){count++;}};};nextItem=false;assert.throws(TypeError,function(){new Map(iterable);});assert.sameValue(count,1,'count');nextItem=Symbol.for('key');assert.throws(TypeError,function(){new WeakMap(iterable);});assert.sameValue(count,2,'count');" Program.both = true :=
  by kernel_rfl

theorem noReset : accepted "var count=0;var nextItem;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:nextItem,done:false};},return:function(){count++;}};};nextItem=false;assert.throws(TypeError,function(){new Map(iterable);});assert.sameValue(count,1,'count');nextItem=Symbol.for('key');assert.throws(TypeError,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" Program.both = false :=
  by kernel_rfl

theorem postfixLine : accepted "var count=0;var nextItem;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:nextItem,done:false};},return:function(){count/*\n*/++;}};};nextItem=false;assert.throws(TypeError,function(){new Map(iterable);});assert.sameValue(count,1,'count');nextItem=Symbol.for('key');assert.throws(TypeError,function(){new WeakMap(iterable);});assert.sameValue(count,2,'count');" Program.both = false :=
  by kernel_rfl

theorem throwLine : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){count+=1;}};};WeakMap.prototype.set=function(){throw/*\n*/new Error();}\nassert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" Program.both = false :=
  by kernel_rfl

theorem returnLine : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return/*\r*/{next:function(){return {value:[],done:false};},return:function(){count+=1;}};};WeakMap.prototype.set=function(){throw new Error();}\nassert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" Program.both = false :=
  by kernel_rfl

theorem noASI : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){count+=1;}};};WeakMap.prototype.set=function(){throw new Error();}assert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" Program.both = false :=
  by kernel_rfl

theorem rejectSuffix : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){count+=1;}};};WeakMap.prototype.set=function(){throw new Error();}\nassert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');count++;" Program.both = false :=
  by kernel_rfl

theorem noHelper : accepted "var count=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:[],done:false};},return:function(){count+=1;}};};WeakMap.prototype.set=function(){throw new Error();}\nassert.throws(Error,function(){new WeakMap(iterable);});assert.sameValue(count,1,'count');" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.KeyedConstructor
