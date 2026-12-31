import Test262TemporalWallLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalWallLimit.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "assert.throws(RangeError,()=>new Temporal.ZonedDateTime(0n,\"UTC\").until(\"+280000-07-09T14:23[Europe/Berlin]\"),\"case\");" = true := by kernel_rfl
example : accepts "const arg=\"-300000-11-26T17:00[Europe/Berlin]\";const instance=new Temporal.ZonedDateTime(0n,\"UTC\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(arg,instance),\"case\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(instance,arg),\"case\");" = true := by kernel_rfl
example : accepts "for(const disambiguation of [\"compatible\",\"earlier\",\"later\",\"reject\"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23[Europe/Berlin]\",{disambiguation}),`hi ${disambiguation}`);}assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23+02:00[Europe/Berlin]\",{offset:\"ignore\"}),`bye`);" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>new Temporal.Duration(1).round({largestUnit:\"years\",relativeTo:\"+280000-07-09T14:23[Europe/Berlin]\"}),\"case\");" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>new Temporal.Duration(1).total({unit:\"years\",relativeTo:\"-300000-11-26T17:00[Europe/Berlin]\"}),\"case\");" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(2),{relativeTo:\"+280000-07-09T14:23[Europe/Berlin]\"}),\"case\");" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>new Temporal.ZonedDateTime(0n,\"UTC\").until(\"2024-07-09T14:23[Europe/Berlin]\"),\"case\");" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>new Temporal.ZonedDateTime(0n,\"UTC\").with(\"+280000-07-09T14:23[Europe/Berlin]\"),\"case\");" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>new Temporal.ZonedDateTime(0n,\"UTC\").until(\"+280000-07-09T14:23Z[Europe/Berlin]\"),\"case\");" = false := by kernel_rfl
example : accepts "const arg=\"-300000-11-26T17:00[Europe/Berlin]\";const instance=new Temporal.ZonedDateTime(0n,\"UTC\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(instance,arg),\"case\");assert.throws(RangeError,()=>Temporal.ZonedDateTime.compare(instance,arg),\"case\");" = false := by kernel_rfl
example : accepts "for(const disambiguation of [\"compatible\",\"earlier\",\"later\",\"reject\"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23[Europe/Berlin]\",{disambiguation}),`hi ${disambiguation}`);}assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23+02:00[Europe/Berlin]\",{offset:\"use\"}),`bye`);" = false := by kernel_rfl
example : accepts "for(const disambiguation of [\"compatible\",\"earlier\",\"reject\"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23[Europe/Berlin]\",{disambiguation}),`hi ${disambiguation}`);}assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23+02:00[Europe/Berlin]\",{offset:\"ignore\"}),`bye`);" = false := by kernel_rfl
example : accepts "for(const disambiguation of [\"compatible\",\"earlier\",\"later\",\"reject\"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23[Europe/Berlin]\",{disambiguation}),`hi ${value}`);}assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23+02:00[Europe/Berlin]\",{offset:\"ignore\"}),`bye`);" = false := by kernel_rfl
example : accepts "for(const disambiguation of [\"compatible\",\"earlier\",\"later\",\"reject\"]){assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23[Europe/Berlin]\",{disambiguation}),`hi ${disambiguation}`);}assert.throws(RangeError,()=>Temporal.ZonedDateTime.from(\"+280000-07-09T14:23[Europe/Berlin]\",{offset:\"ignore\"}),`bye`);" = false := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>new Temporal.Duration(1).round({largestUnit:\"years\",relativeTo:\"+280000-07-09T14:23[Europe/Bogus]\"}),\"case\");" = false := by kernel_rfl
-- total stops before reading unit. round must first accept largestUnit.
example : accepts "assert.throws(RangeError,()=>new Temporal.Duration(1).total({unit:\"centuries\",relativeTo:\"-300000-11-26T17:00[Europe/Berlin]\"}),\"case\");" = true := by kernel_rfl
example : accepts "assert.throws(RangeError,()=>new Temporal.Duration(1).round({largestUnit:\"centuries\",relativeTo:\"+280000-07-09T14:23[Europe/Berlin]\"}));" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,()=>Temporal.Duration.compare(new Temporal.Duration(1),new Temporal.Duration(2),{relativeTo:\"+280000-07-09T14:23[Europe/Berlin]\"}),\"case\");" = false := by kernel_rfl

example : WallLimit.remote (limit + 2 * nsPerDay) = false := by kernel_rfl
example : WallLimit.remote (-limit - 2 * nsPerDay - 1) = true := by kernel_rfl

end JsProof.Test262.TemporalWallLimit.Examples

#print axioms JsProof.Objects.Temporal.WallLimit.near
#print axioms JsProof.Objects.Temporal.WallLimit.offset
#print axioms JsProof.Objects.Temporal.WallLimit.beyond
#print axioms JsProof.Objects.Temporal.WallLimit.outside
#print axioms JsProof.Objects.Temporal.WallLimit.invalid
#print axioms JsProof.Objects.Temporal.WallLimit.upper
#print axioms JsProof.Objects.Temporal.WallLimit.lower
#print axioms JsProof.Objects.Temporal.WallLimit.absent
#print axioms JsProof.Objects.Temporal.WallLimit.impossible
#print axioms JsProof.Objects.Temporal.WallLimit.someCandidate
#print axioms JsProof.Objects.Temporal.WallLimit.gap
#print axioms JsProof.Objects.Temporal.WallLimit.before
#print axioms JsProof.Objects.Temporal.WallLimit.every
#print axioms JsProof.Objects.Temporal.WallLimit.boundary
#print axioms JsProof.Objects.Temporal.WallLimit.parsed
#print axioms JsProof.Objects.Temporal.WallLimit.checked


#print axioms JsProof.Test262.TemporalWallLimit.refuse
#print axioms JsProof.Test262.TemporalWallLimit.member
#print axioms JsProof.Test262.TemporalWallLimit.compare
#print axioms JsProof.Test262.TemporalWallLimit.readRelative
#print axioms JsProof.Test262.TemporalWallLimit.relativeRun
#print axioms JsProof.Test262.TemporalWallLimit.roundTrip
#print axioms JsProof.Test262.TemporalWallLimit.settings
#print axioms JsProof.Test262.TemporalWallLimit.fromCall
#print axioms JsProof.Test262.TemporalWallLimit.factoryRun
#print axioms JsProof.Test262.TemporalWallLimit.witness
#print axioms JsProof.Test262.TemporalWallLimit.verified
#print axioms JsProof.Test262.TemporalWallLimit.realized
#print axioms JsProof.Test262.TemporalWallLimit.prove
