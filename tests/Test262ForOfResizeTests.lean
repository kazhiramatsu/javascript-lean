import Test262ForOfResize
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Resize.Tests

def proven (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false



def program (op : String) :=
  "function CreateRab(buffer_byte_length,ctor){" ++
  "const rab=CreateResizableArrayBuffer(buffer_byte_length,2*buffer_byte_length);" ++
  "let ta_write=new ctor(rab);for(let i=0;i<buffer_byte_length/ctor.BYTES_PER_ELEMENT;++i)" ++
  "{ta_write[i]=MayNeedBigInt(ta_write,i%128);}return rab;}" ++
  "for(let ctor of ctors){const no_elements=10;const offset=2;" ++
  "const buffer_byte_length=no_elements*ctor.BYTES_PER_ELEMENT;" ++
  "const byte_offset=offset*ctor.BYTES_PER_ELEMENT;let rab=CreateRab(buffer_byte_length,ctor);" ++
  "const ta1=new ctor(rab,byte_offset);" ++ op ++ "}"

def throws (amount : String) :=
  "assert.throws(TypeError,()=>{TestIterationAndResize(ta1,null,rab,8," ++ amount ++ ");});"

-- The eighth delivery was the last item at the original extent.
-- An invalid view on the next call still throws.
example : proven (program (throws "byte_offset / 2")) = true := by kernel_rfl
example : proven (program (throws "byte_offset")) = false := by kernel_rfl

def shaped (answer : String) :=
  program ("TestIterationAndResize(ta1," ++ answer ++ ",rab,3,byte_offset);")

example : proven (shaped "[2,3,4]") = true := by kernel_rfl
example : proven (shaped "[2,3]") = false := by kernel_rfl

def extended (pad : String) :=
  program ("{let expected=[];for(let i=offset;i<no_elements;++i){expected.push(i%128);}" ++
    pad ++ "TestIterationAndResize(ta1,expected,rab,3,buffer_byte_length*2);}")

example : proven (extended "for(let i=0;i<no_elements;++i){expected.push(0);}") = true :=
  by kernel_rfl
example : proven (extended "") = false := by kernel_rfl

example : proven (program
  "TestIterationAndResize(ta2,[2,3,4],rab,3,byte_offset);") = false := by kernel_rfl

example : proven (program
  "TestIterationAndResize(ta1,[2,3,4],rab,3,byte_offset);const ta1=new ctor(rab);") = false :=
  by kernel_rfl

example : proven (program
  "assert.throws(TypeError,()/*\n*/=>{TestIterationAndResize(ta1,null,rab,2,0);});") = false :=
  by kernel_rfl

example : proven (program
  "TestIterationAndResize(ta1,[2,3,4],rab,3,999);") = false := by kernel_rfl

example : proven (program (throws "0") ++ "x();") = false := by kernel_rfl

def shared (ret : String) :=
  "function CollectValues(ta){let values=[];for(const value of ta){values.push(Number(value));}" ++
  "return" ++ ret ++ "values;}for(let ctor of ctors){const no_elements=10;const offset=2;" ++
  "const buffer_byte_length=no_elements*ctor.BYTES_PER_ELEMENT;" ++
  "const rab=CreateResizableArrayBuffer(buffer_byte_length,2*buffer_byte_length);" ++
  "const byte_offset=offset*ctor.BYTES_PER_ELEMENT;let ta_write=new ctor(rab);" ++
  "for(let i=0;i<no_elements;++i){ta_write[i]=MayNeedBigInt(ta_write,i%128);}" ++
  "const ta=new ctor(rab,byte_offset,1);assert.compareArray(CollectValues(ta),[2]);" ++
  "const ta2=new ctor(rab,buffer_byte_length);assert.compareArray(CollectValues(ta2),[]);}"

example : proven (shared " ") = true := by kernel_rfl
example : proven (shared "\n") = false := by kernel_rfl


end JsProof.Test262.ForOf.Resize.Tests

#print axioms JsProof.Test262.ForOf.Resize.scalar
#print axioms JsProof.Test262.ForOf.Resize.conversion
#print axioms JsProof.Test262.ForOf.Resize.observed
#print axioms JsProof.Test262.ForOf.Resize.number_of_scalar
#print axioms JsProof.Test262.ForOf.Resize.zero
#print axioms JsProof.Test262.ForOf.Resize.exactBelow
#print axioms JsProof.Test262.ForOf.Resize.exact_at
#print axioms JsProof.Test262.ForOf.Resize.ten
#print axioms JsProof.Test262.ForOf.Resize.array
#print axioms JsProof.Test262.ForOf.Resize.Write
#print axioms JsProof.Test262.ForOf.Resize.put
#print axioms JsProof.Test262.ForOf.Resize.Seed
#print axioms JsProof.Test262.ForOf.Resize.fill
#print axioms JsProof.Test262.ForOf.Resize.stable
#print axioms JsProof.Test262.ForOf.Resize.Seed.read
#print axioms JsProof.Test262.ForOf.Resize.sample
#print axioms JsProof.Test262.ForOf.Resize.load
#print axioms JsProof.Test262.ForOf.Resize.Image
#print axioms JsProof.Test262.ForOf.Resize.initial
#print axioms JsProof.Test262.ForOf.Resize.seeded
#print axioms JsProof.Test262.ForOf.Resize.sameBytes
#print axioms JsProof.Test262.ForOf.Resize.grownBytes
#print axioms JsProof.Test262.ForOf.Resize.stored_after
#print axioms JsProof.Test262.ForOf.Resize.Extent
#print axioms JsProof.Test262.ForOf.Resize.Extent.size
#print axioms JsProof.Test262.ForOf.Resize.Change
#print axioms JsProof.Test262.ForOf.Resize.Scenario
#print axioms JsProof.Test262.ForOf.Resize.Scenario.record
#print axioms JsProof.Test262.ForOf.Resize.Scenario.after
#print axioms JsProof.Test262.ForOf.Resize.State
#print axioms JsProof.Test262.ForOf.Resize.start
#print axioms JsProof.Test262.ForOf.Resize.State.bound
#print axioms JsProof.Test262.ForOf.Resize.State.current
#print axioms JsProof.Test262.ForOf.Resize.pull
#print axioms JsProof.Test262.ForOf.Resize.due
#print axioms JsProof.Test262.ForOf.Resize.State.next
#print axioms JsProof.Test262.ForOf.Resize.completion
#print axioms JsProof.Test262.ForOf.Resize.body
#print axioms JsProof.Test262.ForOf.Resize.engine
#print axioms JsProof.Test262.ForOf.Resize.valid
#print axioms JsProof.Test262.ForOf.Resize.evaluate
#print axioms JsProof.Test262.ForOf.Resize.accepted
#print axioms JsProof.Test262.ForOf.Resize.failed_iff
#print axioms JsProof.Test262.ForOf.Resize.room
#print axioms JsProof.Test262.ForOf.Resize.item
#print axioms JsProof.Test262.ForOf.Resize.exhausted
#print axioms JsProof.Test262.ForOf.Resize.invalid
#print axioms JsProof.Test262.ForOf.Resize.Effect
#print axioms JsProof.Test262.ForOf.Resize.Ready
#print axioms JsProof.Test262.ForOf.Resize.only_once
#print axioms JsProof.Test262.ForOf.Resize.transfer
#print axioms JsProof.Test262.ForOf.Resize.read
#print axioms JsProof.Test262.ForOf.Resize.no_request
#print axioms JsProof.Test262.ForOf.Resize.no_effect
#print axioms JsProof.Test262.ForOf.Resize.Visits
#print axioms JsProof.Test262.ForOf.Resize.Visits.count
#print axioms JsProof.Test262.ForOf.Resize.Visits.shared
#print axioms JsProof.Test262.ForOf.Resize.Visits.effect
#print axioms JsProof.Test262.ForOf.Resize.simulate
#print axioms JsProof.Test262.ForOf.Resize.Finished
#print axioms JsProof.Test262.ForOf.Resize.terminal
#print axioms JsProof.Test262.ForOf.Resize.Measured
#print axioms JsProof.Test262.ForOf.Resize.measured
#print axioms JsProof.Test262.ForOf.Resize.checkAt
#print axioms JsProof.Test262.ForOf.Resize.Confirmed
#print axioms JsProof.Test262.ForOf.Resize.accepted_of_finished
#print axioms JsProof.Test262.ForOf.Resize.checkAt_iff
#print axioms JsProof.Test262.ForOf.Resize.kinds
#print axioms JsProof.Test262.ForOf.Resize.complete
#print axioms JsProof.Test262.ForOf.Resize.Program
#print axioms JsProof.Test262.ForOf.Resize.check
#print axioms JsProof.Test262.ForOf.Resize.Verified
#print axioms JsProof.Test262.ForOf.Resize.check_iff
#print axioms JsProof.Test262.ForOf.Resize.piece
#print axioms JsProof.Test262.ForOf.Resize.scan
#print axioms JsProof.Test262.ForOf.Resize.lex
#print axioms JsProof.Test262.ForOf.Resize.allocate
#print axioms JsProof.Test262.ForOf.Resize.width
#print axioms JsProof.Test262.ForOf.Resize.write
#print axioms JsProof.Test262.ForOf.Resize.collect
#print axioms JsProof.Test262.ForOf.Resize.fresh
#print axioms JsProof.Test262.ForOf.Resize.prelude
#print axioms JsProof.Test262.ForOf.Resize.names
#print axioms JsProof.Test262.ForOf.Resize.reset
#print axioms JsProof.Test262.ForOf.Resize.offset
#print axioms JsProof.Test262.ForOf.Resize.view
#print axioms JsProof.Test262.ForOf.Resize.listTail
#print axioms JsProof.Test262.ForOf.Resize.literal
#print axioms JsProof.Test262.ForOf.Resize.pushLoop
#print axioms JsProof.Test262.ForOf.Resize.expectedLoop
#print axioms JsProof.Test262.ForOf.Resize.expected
#print axioms JsProof.Test262.ForOf.Resize.timing
#print axioms JsProof.Test262.ForOf.Resize.extent
#print axioms JsProof.Test262.ForOf.Resize.observe
#print axioms JsProof.Test262.ForOf.Resize.scenarios
#print axioms JsProof.Test262.ForOf.Resize.parse
#print axioms JsProof.Test262.ForOf.Resize.constructors
#print axioms JsProof.Test262.ForOf.Resize.roster_length
#print axioms JsProof.Test262.ForOf.Resize.Calls
#print axioms JsProof.Test262.ForOf.Resize.calls
#print axioms JsProof.Test262.ForOf.Resize.Family
#print axioms JsProof.Test262.ForOf.Resize.all_kinds
#print axioms JsProof.Test262.ForOf.Resize.Pass
#print axioms JsProof.Test262.ForOf.Resize.pass_both
#print axioms JsProof.Test262.ForOf.Resize.replay
#print axioms JsProof.Test262.ForOf.Resize.checked
