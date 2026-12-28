import Test262Reflexivity
import Test262SuppressionProperties
import Test262SuppressionConstructor
import Test262SuppressionRealmCase

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression.Controls

def accepts (k : Profile) (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any (verify k)
  | .error _ => false

theorem boolean_message : accepts .properties
    "var result=new SuppressedError(undefined,undefined,true);verifyProperty(result,'message',{configurable:true,value:'true',writable:true,enumerable:false});" = true := by kernel_rfl

theorem false_conversion : accepts .properties
    "var item=new SuppressedError(undefined,undefined,false);verifyProperty(item,'message',{value:'no',writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem hook_throw : accepts .plain
    "var m={ [Symbol.toPrimitive]:undefined,toString(){throw new Test262Error();},valueOf(){throw 'wrong';}};assert.throws(Test262Error,()=>{new SuppressedError(undefined,undefined,m);});" = true := by kernel_rfl

theorem symbol_return : accepts .plain
    "var m={[Symbol.toPrimitive](){return Symbol();},toString(){throw 'a';},valueOf(){throw 'b';}};assert.throws(TypeError,()=>{new SuppressedError(undefined,undefined,m);});" = true := by kernel_rfl

theorem poison_first : accepts .plain
    "var m={[Symbol.toPrimitive](){throw 'early';},toString(){throw new Test262Error();},valueOf(){throw 'b';}};assert.throws(Test262Error,()=>{new SuppressedError(undefined,undefined,m);});" = false := by kernel_rfl

theorem bad_line : accepts .plain
    "var m=Symbol();assert.throws(TypeError,()\n=>{new SuppressedError(undefined,undefined,m);});" = false := by kernel_rfl

theorem wrong_own : accepts .plain
    "var first=new SuppressedError([]);assert.sameValue(Object.prototype.hasOwnProperty.call(first,'message'),true);" = false := by kernel_rfl

theorem with_helper : accepts .helper
    "assert.sameValue(isConstructor(SuppressedError),true);new SuppressedError();" = true := by kernel_rfl

theorem no_helper : accepts .plain
    "assert.sameValue(isConstructor(SuppressedError),true);new SuppressedError();" = false := by kernel_rfl

theorem wrong_alias : accepts .properties
    "verifyProperty(SuppressedError.prototype,'constructor',{value:'SuppressedError',enumerable:false,writable:true,configurable:true});" = false := by kernel_rfl

theorem frozen : accepts .properties
    "assert.sameValue(typeof SuppressedError.prototype,'object');verifyProperty(SuppressedError,'prototype',{enumerable:false,writable:false,configurable:false});" = true := by kernel_rfl

theorem wrong_target : accepts .plain
    "var custom={x:9};var newt=new Proxy(function(){},{get(t,p){if(p==='prototype'){return custom;}return t[p];}});var obj=Reflect.construct(SuppressedError,[],newt);assert.sameValue(Object.getPrototypeOf(obj),custom);assert.sameValue(obj.x,8);" = false := by kernel_rfl

theorem loop : accepts .plain
    "const values=[false,null,];const NewTarget=new Function();for(const value of values){const NewTargetProxy=new Proxy(NewTarget,{get(t,p){if(p==='prototype'){return value;}return t[p];}});const error=Reflect.construct(SuppressedError,[],NewTargetProxy);assert.sameValue(Object.getPrototypeOf(error),SuppressedError.prototype);}" = true := by kernel_rfl

theorem remote : accepts .host
    "var other=$262.createRealm().global;var newTarget=new other.Function();var err;newTarget.prototype=3;err=Reflect.construct(SuppressedError,[[]],newTarget);assert.sameValue(Object.getPrototypeOf(err),other.SuppressedError.prototype);" = true := by kernel_rfl

theorem flag_then_keys : accepts .plain
    "let messageStringified=false;const message={toString(){messageStringified=true;return 'ok';}};const error={};const suppressed={};const e=new SuppressedError(error,suppressed,message);assert.sameValue(messageStringified,true);const keys=Object.getOwnPropertyNames(e);const messageIndex=keys.indexOf('message');assert.notSameValue(messageIndex,-1);const errorIndex=keys.indexOf('error');assert.sameValue(errorIndex,messageIndex+1);const suppressedIndex=keys.indexOf('suppressed');assert.sameValue(suppressedIndex,errorIndex+1);" = true := by kernel_rfl

end JsProof.Test262.Suppression.Controls

#print axioms JsProof.Test262.Suppression.intrinsics
#print axioms JsProof.Test262.Suppression.expected
#print axioms JsProof.Test262.Suppression.created
#print axioms JsProof.Test262.Suppression.issued
#print axioms JsProof.Test262.Suppression.observation
#print axioms JsProof.Test262.Suppression.writable
#print axioms JsProof.Test262.Suppression.probed
#print axioms JsProof.Test262.Suppression.inspected
#print axioms JsProof.Test262.Suppression.catches
#print axioms JsProof.Test262.Suppression.sequenced
#print axioms JsProof.Test262.Suppression.separate
#print axioms JsProof.Test262.Suppression.chain
#print axioms JsProof.Test262.Suppression.searched
#print axioms JsProof.Test262.Suppression.adjacent
#print axioms JsProof.Test262.Suppression.ordered
#print axioms JsProof.Test262.Suppression.trapped
#print axioms JsProof.Test262.Suppression.applied
#print axioms JsProof.Test262.Suppression.foreign_default
#print axioms JsProof.Test262.Suppression.remote_effect
#print axioms JsProof.Test262.Suppression.walked
#print axioms JsProof.Test262.Suppression.visited
#print axioms JsProof.Test262.Suppression.executed
#print axioms JsProof.Test262.Suppression.verified
#print axioms JsProof.Test262.Suppression.proved
#print axioms JsProof.Test262.Suppression.pass
#print axioms JsProof.Test262.SuppressionProperties.pass
#print axioms JsProof.Test262.SuppressionConstructor.pass
#print axioms JsProof.Test262.SuppressionRealmCase.pass
#print axioms JsProof.Test262.Suppression.Controls.boolean_message
#print axioms JsProof.Test262.Suppression.Controls.false_conversion
#print axioms JsProof.Test262.Suppression.Controls.hook_throw
#print axioms JsProof.Test262.Suppression.Controls.symbol_return
#print axioms JsProof.Test262.Suppression.Controls.poison_first
#print axioms JsProof.Test262.Suppression.Controls.bad_line
#print axioms JsProof.Test262.Suppression.Controls.wrong_own
#print axioms JsProof.Test262.Suppression.Controls.with_helper
#print axioms JsProof.Test262.Suppression.Controls.no_helper
#print axioms JsProof.Test262.Suppression.Controls.wrong_alias
#print axioms JsProof.Test262.Suppression.Controls.frozen
#print axioms JsProof.Test262.Suppression.Controls.wrong_target
#print axioms JsProof.Test262.Suppression.Controls.loop
#print axioms JsProof.Test262.Suppression.Controls.remote
#print axioms JsProof.Test262.Suppression.Controls.flag_then_keys
#print axioms JsProof.Objects.Suppressed.omitted
#print axioms JsProof.Objects.Suppressed.layout
#print axioms JsProof.Objects.Suppressed.marked
#print axioms JsProof.Objects.Suppressed.finish_iff
#print axioms JsProof.Objects.Suppressed.writes
#print axioms JsProof.Objects.Suppressed.populate_iff
#print axioms JsProof.Objects.Suppressed.thrown
#print axioms JsProof.Objects.Suppressed.selected
#print axioms JsProof.Objects.Suppressed.construct_iff
#print axioms JsProof.Objects.Suppressed.default_target
#print axioms JsProof.Objects.Suppressed.abrupt
#print axioms JsProof.Objects.Suppressed.object
#print axioms JsProof.Objects.Suppressed.fallback
