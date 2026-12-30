import Test262TemporalOffsetTypes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalOffsetTypes.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any approved

example : accepts "const timeZone=\"UTC\";const datetime=new Temporal.ZonedDateTime(1_000_000_000_987_654_321n,timeZone);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.ZonedDateTime.compare(arg,datetime),`\"${offset} is not a valid offset string (second argument)`);assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.ZonedDateTime.compare(datetime,arg),`\"${offset} is not a valid offset string (second argument)`);});" = true := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const offsetOptions=[\"reject\",\"use\"];const badOffsets=[\"-09:0000\",{},Symbol(),true,10n,];offsetOptions.forEach((offsetOption)=>{badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"||(typeof offset===\"object\"&&offset!==null)?RangeError:TypeError,()=>Temporal.ZonedDateTime.from(arg,{offset:offsetOption}),`\"${String(offset)} is not a valid offset string (with offset option ${offsetOption})`);});});" = true := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.equals(arg),`\"${offset} is not a valid offset string`);});" = true := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.since(arg),`\"${offset} is not a valid offset string`);});" = true := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.until(arg),`\"${offset} is not a valid offset string`);});" = true := by kernel_rfl
example : accepts "const d1=new Temporal.Duration(0,1,0,280);const d2=new Temporal.Duration(0,1,0,281);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:28,offset,timeZone:\"UTC\"};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.Duration.compare(d1,d2,{relativeTo}),`\"${offset} is not a valid offset string`);});" = true := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.Duration(1,0,0,0,24);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.round({largestUnit:\"years\",relativeTo}),`\"${offset}\" is not a valid offset string`);});" = true := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.Duration(1,0,0,0,24);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.total({unit:\"days\",relativeTo}),`\"${offset}\" is not a valid offset string`);});" = true := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const datetime=new Temporal.ZonedDateTime(1_000_000_000_987_654_321n,timeZone);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.ZonedDateTime.compare(datetime,arg),`\"${offset} is not a valid offset string (second argument)`);assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.ZonedDateTime.compare(datetime,arg),`\"${offset} is not a valid offset string (second argument)`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const datetime=new Temporal.ZonedDateTime(1__000_000_000_987_654_321n,timeZone);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.ZonedDateTime.compare(arg,datetime),`\"${offset} is not a valid offset string (second argument)`);assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.ZonedDateTime.compare(datetime,arg),`\"${offset} is not a valid offset string (second argument)`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const datetime=new Temporal.ZonedDateTime(1_000_000_000_997_654_321n,timeZone);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.ZonedDateTime.compare(arg,datetime),`\"${offset} is not a valid offset string (second argument)`);assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.ZonedDateTime.compare(datetime,arg),`\"${offset} is not a valid offset string (second argument)`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const offsetOptions=[\"reject\",\"use\"];const badOffsets=[\"-09:0000\",{},Symbol(),true,10n,];offsetOptions.forEach((offsetOption)=>{badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"||(typeof offset===\"object\"&&offset===null)?RangeError:TypeError,()=>Temporal.ZonedDateTime.from(arg,{offset:offsetOption}),`\"${String(offset)} is not a valid offset string (with offset option ${offsetOption})`);});});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const offsetOptions=[\"reject\",\"use\"];const badOffsets=[\"-09:0000\",{},Symbol(),true,10n,];offsetOptions.forEach((offsetOption)=>{badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"||(typeof offset===\"object\"&&offset!==null)?RangeError:TypeError,()=>Temporal.ZonedDateTime.from(arg,{offset:offsetOption}),`\"${offset} is not a valid offset string (with offset option ${offsetOption})`);});});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const offsetOptions=[\"other\",\"use\"];const badOffsets=[\"-09:0000\",{},Symbol(),true,10n,];offsetOptions.forEach((offsetOption)=>{badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"||(typeof offset===\"object\"&&offset!==null)?RangeError:TypeError,()=>Temporal.ZonedDateTime.from(arg,{offset:offsetOption}),`\"${String(offset)} is not a valid offset string (with offset option ${offsetOption})`);});});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const offsetOptions=[\"reject\",\"use\"];const badOffsets=[\"-09:0000\",{},Symbol(),true,10n,];offsetOptions.forEach((bad)=>{badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"||(typeof offset===\"object\"&&offset!==null)?RangeError:TypeError,()=>Temporal.ZonedDateTime.from(arg,{offset:offsetOption}),`\"${String(offset)} is not a valid offset string (with offset option ${offsetOption})`);});});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const offsetOptions=[\"reject\",\"use\"];const badOffsets=[\"-09:0000\",{},Symbol(),true,10n,];offsetOptions.forEach((offsetOption)=>{badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(timeZone)===\"string\"||(typeof offset===\"object\"&&offset!==null)?RangeError:TypeError,()=>Temporal.ZonedDateTime.from(arg,{offset:offsetOption}),`\"${String(offset)} is not a valid offset string (with offset option ${offsetOption})`);});});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const badOffsets=[\"+01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.equals(arg),`\"${offset} is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const badOffsets=[\"01:00\",\"-05\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.since(arg),`\"${offset} is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.ZonedDateTime(0n,timeZone);const badOffsets=[\"01:00\",\"+01:59:59\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.until(arg),`\"${offset} is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const d1=new Temporal.Duration(0,1,0,280);const d2=new Temporal.Duration(0,1,0,281);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:28,offset,timeZone:\"UTC\"};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>Temporal.Duration.compare(d1,d1,{relativeTo}),`\"${offset} is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.Duration(1,0,0,0,24);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.round({largestUnit:\"hours\",relativeTo}),`\"${offset}\" is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.Duration(1,0,0,0,24);const badOffsets=[\"01:00\",\"-5\",\"-00:0066\",5,20n,null,false,];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:29,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.total({unit:\"days\",relativeTo}),`\"${offset}\" is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.Duration(1,0,0,0,24);const badOffsets=[Symbol(),];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.total({unit:\"days\",relativeTo}),`\"${offset}\" is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.Duration(1,0,0,0,24);const badOffsets=[{},];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.round({largestUnit:\"years\",relativeTo}),`\"${offset}\" is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const instance=new Temporal.Duration(1,0,0,0,24);const badOffsets=[undefined,];badOffsets.forEach((offset)=>{const relativeTo={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"?RangeError:TypeError,()=>instance.total({unit:\"days\",relativeTo}),`\"${offset}\" is not a valid offset string`);});" = false := by kernel_rfl
example : accepts "const timeZone=\"UTC\";const offsetOptions=[\"reject\",\"use\"];const badOffsets=[\"-09:0000\",{},Symbol(),true,10n,];offsetOptions.forEach((offsetOption)=>{badOffsets.forEach((offset)=>{const arg={year:2021,month:10,day:28,offset,timeZone};assert.throws(typeof(offset)===\"string\"||(typeof offset===\"object\"&&offset!==null)?RangeError:TypeError,()=>Temporal.ZonedDateTime.from(arg,{offset:offsetOption}),`\"${String(offset)} is not a valid offset string (with offset option ${offsetOption})`);});});f();" = false := by kernel_rfl

end JsProof.Test262.TemporalOffsetTypes.Examples

#print axioms JsProof.Test262.TemporalOffsetTypes.listed
#print axioms JsProof.Test262.TemporalOffsetTypes.Home.keep
#print axioms JsProof.Test262.TemporalOffsetTypes.Home.relative
#print axioms JsProof.Test262.TemporalOffsetTypes.possible
#print axioms JsProof.Test262.TemporalOffsetTypes.Rejected.more
#print axioms JsProof.Test262.TemporalOffsetTypes.rejected
#print axioms JsProof.Test262.TemporalOffsetTypes.Rejected.convert
#print axioms JsProof.Test262.TemporalOffsetTypes.numeric
#print axioms JsProof.Test262.TemporalOffsetTypes.object_fault
#print axioms JsProof.Test262.TemporalOffsetTypes.build
#print axioms JsProof.Test262.TemporalOffsetTypes.Bound.more
#print axioms JsProof.Test262.TemporalOffsetTypes.initial
#print axioms JsProof.Test262.TemporalOffsetTypes.Bound.ready
#print axioms JsProof.Test262.TemporalOffsetTypes.Bound.operands
#print axioms JsProof.Test262.TemporalOffsetTypes.order
#print axioms JsProof.Test262.TemporalOffsetTypes.failure
#print axioms JsProof.Test262.TemporalOffsetTypes.found
#print axioms JsProof.Test262.TemporalOffsetTypes.relative
#print axioms JsProof.Test262.TemporalOffsetTypes.copy
#print axioms JsProof.Test262.TemporalOffsetTypes.enter
#print axioms JsProof.Test262.TemporalOffsetTypes.possibleLabel
#print axioms JsProof.Test262.TemporalOffsetTypes.label
#print axioms JsProof.Test262.TemporalOffsetTypes.attempt
#print axioms JsProof.Test262.TemporalOffsetTypes.body
#print axioms JsProof.Test262.TemporalOffsetTypes.evaluate
#print axioms JsProof.Test262.TemporalOffsetTypes.sameValues
#print axioms JsProof.Test262.TemporalOffsetTypes.inner
#print axioms JsProof.Test262.TemporalOffsetTypes.declaration
#print axioms JsProof.Test262.TemporalOffsetTypes.outer
#print axioms JsProof.Test262.TemporalOffsetTypes.verified


#print axioms JsProof.Test262.TemporalOffsetTypes.prove
