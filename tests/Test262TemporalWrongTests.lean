import Test262TemporalWrong
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemporalWrong.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

theorem optionsAndInitial : checked r#"assert.throws(TypeError,()=>Temporal.PlainDate.from(),"no argument");const primitiveTests=[[1n,"big"],["","text"],[undefined,"u"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} does not convert to a valid ISO string with options ${options}`);}}const typeErrorTests=[[Temporal.PlainDate.prototype,"p"],[{},"o"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} is not a valid property bag and does not convert to a string with options ${options}`);}}"# = some true := by kernel_rfl

theorem compareBoth : checked r#"const primitiveTests=[[null,"zero"],[false,"b"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2020,2,29)),`${description} test`);assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,2,29),arg),`${description} test`);}const typeErrorTests=[[Temporal.PlainDate,"C"],[Symbol(),"k"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2020,2,29)),`${description} test`);assert.throws(TypeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,2,29),arg),`${description} test`);}"# = some true := by kernel_rfl

theorem boundZone : checked r#"const timeZone="UTC";const other=new Temporal.ZonedDateTime(3n,timeZone);const primitiveTests=[[1,"n"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.ZonedDateTime.compare(arg,other),`${description} test`);assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.ZonedDateTime.compare(other,arg),`${description} test`);}const typeErrorTests=[[Temporal.ZonedDateTime.prototype,"self"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.ZonedDateTime.compare(arg,other),`${description} test`);assert.throws(TypeError,()=>Temporal.ZonedDateTime.compare(other,arg),`${description} test`);}"# = some true := by kernel_rfl

theorem wrapper : checked r#"const instance=new Temporal.PlainDate(2010,5,24);const primitiveTests=[[null,"x"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"}),`${description} test`);}const typeErrorTests=[[Temporal.PlainTime.prototype,"p"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"}),`${description} test`);}"# = some true := by kernel_rfl

theorem undefinedMidnight : checked r#"const instance=new Temporal.PlainDate(2010,5,24);const primitiveTests=[[undefined,"x"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"}),`${description} test`);}const typeErrorTests=[[Temporal.PlainTime.prototype,"p"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"}),`${description} test`);}"# = some false := by kernel_rfl

theorem realInput : checked r#"assert.throws(TypeError,()=>Temporal.PlainDate.from(),"no argument");const primitiveTests=[[1n,"big"],["2005-09-21","text"],[undefined,"u"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} does not convert to a valid ISO string with options ${options}`);}}const typeErrorTests=[[Temporal.PlainDate.prototype,"p"],[{},"o"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} is not a valid property bag and does not convert to a string with options ${options}`);}}"# = some false := by kernel_rfl

theorem wrongPrototype : checked r#"assert.throws(TypeError,()=>Temporal.PlainDate.from(),"no argument");const primitiveTests=[[1n,"big"],["","text"],[undefined,"u"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} does not convert to a valid ISO string with options ${options}`);}}const typeErrorTests=[[Temporal.PlainTime.prototype,"p"],[{},"o"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} is not a valid property bag and does not convert to a string with options ${options}`);}}"# = some false := by kernel_rfl

theorem swappedBranch : checked r#"assert.throws(TypeError,()=>Temporal.PlainDate.from(),"no argument");const primitiveTests=[[1n,"big"],["","text"],[undefined,"u"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? TypeError : RangeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} does not convert to a valid ISO string with options ${options}`);}}const typeErrorTests=[[Temporal.PlainDate.prototype,"p"],[{},"o"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} is not a valid property bag and does not convert to a string with options ${options}`);}}"# = none := by kernel_rfl

theorem wrongNested : checked r#"assert.throws(TypeError,()=>Temporal.PlainDate.from(),"no argument");const primitiveTests=[[1n,"big"],["","text"],[undefined,"u"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(options,arg),`${description} does not convert to a valid ISO string with options ${options}`);}}const typeErrorTests=[[Temporal.PlainDate.prototype,"p"],[{},"o"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} is not a valid property bag and does not convert to a string with options ${options}`);}}"# = none := by kernel_rfl

theorem wrongTemplate : checked r#"assert.throws(TypeError,()=>Temporal.PlainDate.from(),"no argument");const primitiveTests=[[1n,"big"],["","text"],[undefined,"u"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} does not convert to a valid ISO string with options ${options.overflow}`);}}const typeErrorTests=[[Temporal.PlainDate.prototype,"p"],[{},"o"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} is not a valid property bag and does not convert to a string with options ${options}`);}}"# = none := by kernel_rfl

theorem badBinding : checked r#"const timeZone="UTC";const other=new Temporal.ZonedDateTime(3n,other);const primitiveTests=[[1,"n"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.ZonedDateTime.compare(arg,other),`${description} test`);assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.ZonedDateTime.compare(other,arg),`${description} test`);}const typeErrorTests=[[Temporal.ZonedDateTime.prototype,"self"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.ZonedDateTime.compare(arg,other),`${description} test`);assert.throws(TypeError,()=>Temporal.ZonedDateTime.compare(other,arg),`${description} test`);}"# = none := by kernel_rfl

theorem leapDay : checked r#"const primitiveTests=[[null,"zero"],[false,"b"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2021,2,29)),`${description} test`);assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,2,29),arg),`${description} test`);}const typeErrorTests=[[Temporal.PlainDate,"C"],[Symbol(),"k"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2020,2,29)),`${description} test`);assert.throws(TypeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,2,29),arg),`${description} test`);}"# = some false := by kernel_rfl

theorem wrongReceiver : checked r#"const instance=new Temporal.PlainDate(2010,5,24);const primitiveTests=[[null,"x"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>instance.toZonedDateTime({plainTime:instance,timeZone:"UTC"}),`${description} test`);}const typeErrorTests=[[Temporal.PlainTime.prototype,"p"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>instance.toZonedDateTime({plainTime:arg,timeZone:"UTC"}),`${description} test`);}"# = none := by kernel_rfl

theorem badArrow : checked r#"assert.throws(TypeError,()
=>Temporal.PlainDate.from(),"no argument");const primitiveTests=[[1n,"big"],["","text"],[undefined,"u"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} does not convert to a valid ISO string with options ${options}`);}}const typeErrorTests=[[Temporal.PlainDate.prototype,"p"],[{},"o"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} is not a valid property bag and does not convert to a string with options ${options}`);}}"# = none := by kernel_rfl

theorem foreignSite : checked r#"assert.throws(TypeError,()=>Temporal.PlainTime.from(),"no argument");const primitiveTests=[[1n,"big"],["","text"],[undefined,"u"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} does not convert to a valid ISO string with options ${options}`);}}const typeErrorTests=[[Temporal.PlainDate.prototype,"p"],[{},"o"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg),`${description} test`);for(const options of [undefined,{overflow:'constrain'},{overflow:'reject'}]){assert.throws(TypeError,()=>Temporal.PlainDate.from(arg,options),`${description} is not a valid property bag and does not convert to a string with options ${options}`);}}"# = none := by kernel_rfl

theorem tail : checked r#"const primitiveTests=[[null,"zero"],[false,"b"]];for(const [arg,description] of primitiveTests){assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2020,2,29)),`${description} test`);assert.throws(typeof arg === 'string' ? RangeError : TypeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,2,29),arg),`${description} test`);}const typeErrorTests=[[Temporal.PlainDate,"C"],[Symbol(),"k"]];for(const [arg,description] of typeErrorTests){assert.throws(TypeError,()=>Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2020,2,29)),`${description} test`);assert.throws(TypeError,()=>Temporal.PlainDate.compare(new Temporal.PlainDate(2020,2,29),arg),`${description} test`);}throw 0;"# = none := by kernel_rfl

theorem noAnnotationOnly (g : Objects.Temporal.ISO.Goal) :
    Objects.Temporal.ISO.Blocked g (GeneratorMeta.ascii "[u-ca=iso8601]") :=
  Objects.Temporal.ISO.no_body_blocked rfl g

end JsProof.Test262.TemporalWrong.Controls

#print axioms JsProof.Objects.Temporal.ISO.empty_fields
#print axioms JsProof.Objects.Temporal.ISO.no_body_blocked
#print axioms JsProof.Test262.TemporalWrong.Controls.noAnnotationOnly

#print axioms JsProof.Test262.TemporalWrong.stringError
#print axioms JsProof.Test262.TemporalWrong.blankError
#print axioms JsProof.Test262.TemporalWrong.evaluate
#print axioms JsProof.Test262.TemporalWrong.options
#print axioms JsProof.Test262.TemporalWrong.initial
#print axioms JsProof.Test262.TemporalWrong.calls
#print axioms JsProof.Test262.TemporalWrong.optionalLoop
#print axioms JsProof.Test262.TemporalWrong.table
#print axioms JsProof.Test262.TemporalWrong.verified
#print axioms JsProof.Test262.TemporalWrong.realized
#print axioms JsProof.Test262.TemporalWrong.pass
#print axioms JsProof.Test262.TemporalWrong.Controls.optionsAndInitial
#print axioms JsProof.Test262.TemporalWrong.Controls.compareBoth
#print axioms JsProof.Test262.TemporalWrong.Controls.boundZone
#print axioms JsProof.Test262.TemporalWrong.Controls.wrapper
#print axioms JsProof.Test262.TemporalWrong.Controls.undefinedMidnight
#print axioms JsProof.Test262.TemporalWrong.Controls.realInput
#print axioms JsProof.Test262.TemporalWrong.Controls.wrongPrototype
#print axioms JsProof.Test262.TemporalWrong.Controls.swappedBranch
#print axioms JsProof.Test262.TemporalWrong.Controls.wrongNested
#print axioms JsProof.Test262.TemporalWrong.Controls.wrongTemplate
#print axioms JsProof.Test262.TemporalWrong.Controls.badBinding
#print axioms JsProof.Test262.TemporalWrong.Controls.leapDay
#print axioms JsProof.Test262.TemporalWrong.Controls.wrongReceiver
#print axioms JsProof.Test262.TemporalWrong.Controls.badArrow
#print axioms JsProof.Test262.TemporalWrong.Controls.foreignSite
#print axioms JsProof.Test262.TemporalWrong.Controls.tail
