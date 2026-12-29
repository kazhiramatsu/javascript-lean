import Test262TemporalUnitOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalUnitOrder.Examples

def verifies (s : String) := ((lexAll s).toOption.bind parse).map check

example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some true := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDateTime(2005,2,3,4,5,6);const later=new Temporal.PlainDateTime(2022,7,16,17,18,19);const units=[\"year\",\"months\",\"week\",\"days\",\"hours\",\"minute\",\"seconds\",\"millisecond\",\"microseconds\",\"nanoseconds\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>later.since(earlier,{largestUnit,smallestUnit}));}}" = some true := by kernel_rfl
example : verifies "const earlier=new Temporal.ZonedDateTime(2n,\"UTC\");const later=new Temporal.ZonedDateTime(30123n,\"UTC\");const units=[\"month\",\"seconds\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some true := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainYearMonth(2003,11);const later=new Temporal.PlainYearMonth(2005,5);const units=[\"years\",\"month\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some true := by kernel_rfl
example : verifies "const earlier=new Temporal.Instant(10n);const later=new Temporal.Instant(17n);const units=[\"hour\",\"millisecond\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some true := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainTime(7,10);const later=new Temporal.PlainTime(1,2);const units=[\"minute\",\"second\",\"nanosecond\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some true := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"day\",\"hours\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"month\",\"months\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"day\",\"month\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"moonth\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"weeks\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"days\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDateTime(2005,2,3,4,5,6);const units=[\"years\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2005,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"years\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = some false := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx\n++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()\n=>earlier.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<=units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=2;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>later.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(TypeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[largestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,largestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(1,RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.len;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}}" = none := by kernel_rfl
example : verifies "const earlier=new Temporal.PlainDate(2004,2,29);const later=new Temporal.PlainDate(2007,11,1);const units=[\"year\",\"weeks\",\"days\"];for(let largestIdx=1;largestIdx<units.length;largestIdx++){for(let smallestIdx=0;smallestIdx<largestIdx;smallestIdx++){const largestUnit=units[largestIdx];const smallestUnit=units[smallestIdx];assert.throws(RangeError,()=>earlier.until(later,{largestUnit,smallestUnit}));}};" = none := by kernel_rfl

end JsProof.Test262.TemporalUnitOrder.Examples

#print axioms JsProof.Objects.Temporal.UnitOrder.group
#print axioms JsProof.Objects.Temporal.UnitOrder.order
#print axioms JsProof.Objects.Temporal.UnitOrder.accepted
#print axioms JsProof.Objects.Temporal.UnitOrder.recognized
#print axioms JsProof.Objects.Temporal.UnitOrder.inverted
#print axioms JsProof.Objects.Temporal.UnitOrder.Rejected
#print axioms JsProof.Objects.Temporal.UnitOrder.rejects
#print axioms JsProof.Objects.Temporal.UnitOrder.ordered
#print axioms JsProof.Objects.Temporal.UnitOrder.lookup
#print axioms JsProof.Objects.Temporal.UnitOrder.later
#print axioms JsProof.Objects.Temporal.UnitOrder.pairs
#print axioms JsProof.Objects.Temporal.UnitOrder.row
#print axioms JsProof.Objects.Temporal.UnitOrder.indices
#print axioms JsProof.Objects.Temporal.UnitOrder.in_row
#print axioms JsProof.Objects.Temporal.UnitOrder.visits
#print axioms JsProof.Objects.Temporal.UnitOrder.Test
#print axioms JsProof.Objects.Temporal.UnitOrder.each
#print axioms JsProof.Test262.TemporalUnitOrder.options
#print axioms JsProof.Test262.TemporalUnitOrder.Reads
#print axioms JsProof.Test262.TemporalUnitOrder.reads
#print axioms JsProof.Test262.TemporalUnitOrder.Attempt
#print axioms JsProof.Test262.TemporalUnitOrder.attempt
#print axioms JsProof.Test262.TemporalUnitOrder.Loop
#print axioms JsProof.Test262.TemporalUnitOrder.loop
#print axioms JsProof.Test262.TemporalUnitOrder.Actors
#print axioms JsProof.Test262.TemporalUnitOrder.Actors.site
#print axioms JsProof.Test262.TemporalUnitOrder.left
#print axioms JsProof.Test262.TemporalUnitOrder.right
#print axioms JsProof.Test262.TemporalUnitOrder.Both
#print axioms JsProof.Test262.TemporalUnitOrder.Actors.points
#print axioms JsProof.Test262.TemporalUnitOrder.both
#print axioms JsProof.Test262.TemporalUnitOrder.Install
#print axioms JsProof.Test262.TemporalUnitOrder.install
#print axioms JsProof.Test262.TemporalUnitOrder.Both.direction
#print axioms JsProof.Test262.TemporalUnitOrder.Program
#print axioms JsProof.Test262.TemporalUnitOrder.check
#print axioms JsProof.Test262.TemporalUnitOrder.Runs
#print axioms JsProof.Test262.TemporalUnitOrder.Verified
#print axioms JsProof.Test262.TemporalUnitOrder.verified
#print axioms JsProof.Test262.TemporalUnitOrder.realized
#print axioms JsProof.Test262.TemporalUnitOrder.scan
#print axioms JsProof.Test262.TemporalUnitOrder.lexAll
#print axioms JsProof.Test262.TemporalUnitOrder.bindings
#print axioms JsProof.Test262.TemporalUnitOrder.members
#print axioms JsProof.Test262.TemporalUnitOrder.post
#print axioms JsProof.Test262.TemporalUnitOrder.header
#print axioms JsProof.Test262.TemporalUnitOrder.direction
#print axioms JsProof.Test262.TemporalUnitOrder.parse
#print axioms JsProof.Test262.TemporalUnitOrder.Certified
#print axioms JsProof.Test262.TemporalUnitOrder.prove
