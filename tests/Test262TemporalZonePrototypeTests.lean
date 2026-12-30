import Test262TemporalZonePrototype
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalZonePrototype.Examples
open Objects.Temporal

def setup := r#"const actual = [];
const prototypeDescrs = Object.getOwnPropertyDescriptors(Temporal.ZonedDateTime.prototype);
const getters = ["year","month","monthCode","day","hour","minute","second",
                 "millisecond","microsecond","nanosecond","calendar"];
for (const property of getters) {
  Object.defineProperty(Temporal.ZonedDateTime.prototype,property,{
    get(){
      actual.push(`get ${property}`);
      const value=prototypeDescrs[property].get.call(this);
      return {
        toString(){actual.push(`toString ${property}`);return value.toString();},
        valueOf(){actual.push(`valueOf ${property}`);return value;},
      };
    },
  });
}"#

def accepts (s : String) := ((lexAll (setup ++ s)).toOption.bind parse).any check

example : (parse [] : Option Program).isSome = false := by kernel_rfl
example : (loop ((lexAll "const actual = [];\nconst prototypeDescrs = Object.getOwnPropertyDescriptors(Temporal.ZonedDateTime.prototype);\nconst getters = [\"year\",\"month\",\"monthCode\",\"day\",\"hour\",\"minute\",\"second\",\n                 \"millisecond\",\"microsecond\",\"nanosecond\",\"calendar\"];\nfor (const property of getters) {\n  Object.defineProperty(Temporal.ZonedDateTime.prototype,property,{\n    get(){\n      actual.push(`get ${property}`);\n      const value=prototypeDescrs[property].get.call(this);\n      return\n{\n        toString(){actual.push(`toString ${property}`);return value.toString();},\n        valueOf(){actual.push(`valueOf ${property}`);return value;},\n      };\n    },\n  });\n}").toOption.getD [])).isSome = false := by kernel_rfl

example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");Temporal.PlainDate.from(arg);assert.compareArray(actual,[]);" = true := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2001,9,9));Temporal.PlainDate.compare(new Temporal.PlainDate(2001,9,9),arg);assert.compareArray(actual,[]);" = true := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const instance=new Temporal.PlainDate(2001,9,9);instance.equals(arg);assert.compareArray(actual,[]);" = true := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const instance=new Temporal.PlainDate(2001,9,9);instance.since(arg);assert.compareArray(actual,[]);" = true := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const instance=new Temporal.PlainDate(2001,9,9);instance.until(arg);assert.compareArray(actual,[]);" = true := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const instance=new Temporal.Duration(0,0,0,731);instance.round({relativeTo:arg,largestUnit:\"years\"});assert.compareArray(actual,[]);" = true := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"GMT\");Temporal.PlainDate.from(arg);assert.compareArray(actual,[]);" = false := by kernel_rfl
example : accepts "const arg=new Temporal.Instant(-1n,\"UTC\");Temporal.PlainDate.from(arg);assert.compareArray(actual,[]);" = false := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");Temporal.PlainDate.from(arg);actual.push(\"get\");assert.compareArray(actual,[]);" = false := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");Temporal.PlainDate.from(arg);assert.compareArray(actual,actual);" = false := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const instance=new Temporal.PlainDate(2001,9,9);instance.equals(instance);assert.compareArray(actual,[]);" = false := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const instance=new Temporal.PlainDate(2001,9,31);instance.equals(arg);assert.compareArray(actual,[]);" = false := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");const instance=new Temporal.Duration(0,0,0,731);instance.round({relativeTo:arg,largestUnit:\"weeks\"});assert.compareArray(actual,[]);" = false := by kernel_rfl
example : accepts "const arg=new Temporal.ZonedDateTime(-1n,\"UTC\");Temporal.PlainDate.compare(arg,new Temporal.PlainDate(2001,9,9));Temporal.PlainDate.compare(new Temporal.PlainDate(2001,9,9),instance);assert.compareArray(actual,[]);" = false := by kernel_rfl

end JsProof.Test262.TemporalZonePrototype.Examples

#print axioms JsProof.Test262.TemporalZonePrototype.saved
#print axioms JsProof.Test262.TemporalZonePrototype.write
#print axioms JsProof.Test262.TemporalZonePrototype.configure
#print axioms JsProof.Test262.TemporalZonePrototype.fieldsOpen
#print axioms JsProof.Test262.TemporalZonePrototype.pristine
#print axioms JsProof.Test262.TemporalZonePrototype.available
#print axioms JsProof.Test262.TemporalZonePrototype.boot
#print axioms JsProof.Test262.TemporalZonePrototype.guarded
#print axioms JsProof.Test262.TemporalZonePrototype.start
#print axioms JsProof.Test262.TemporalZonePrototype.Started.later
#print axioms JsProof.Test262.TemporalZonePrototype.clean
#print axioms JsProof.Test262.TemporalZonePrototype.options
#print axioms JsProof.Test262.TemporalZonePrototype.balanced
#print axioms JsProof.Test262.TemporalZonePrototype.family
#print axioms JsProof.Test262.TemporalZonePrototype.calculated
#print axioms JsProof.Test262.TemporalZonePrototype.good
#print axioms JsProof.Test262.TemporalZonePrototype.verified
#print axioms JsProof.Test262.TemporalZonePrototype.actual
#print axioms JsProof.Test262.TemporalZonePrototype.make
#print axioms JsProof.Test262.TemporalZonePrototype.enter
#print axioms JsProof.Test262.TemporalZonePrototype.direct
#print axioms JsProof.Test262.TemporalZonePrototype.convert
#print axioms JsProof.Test262.TemporalZonePrototype.invoke
#print axioms JsProof.Test262.TemporalZonePrototype.run
#print axioms JsProof.Test262.TemporalZonePrototype.lengths
#print axioms JsProof.Test262.TemporalZonePrototype.visits
#print axioms JsProof.Test262.TemporalZonePrototype.compare
#print axioms JsProof.Test262.TemporalZonePrototype.realized

#print axioms JsProof.Test262.TemporalZonePrototype.prove
