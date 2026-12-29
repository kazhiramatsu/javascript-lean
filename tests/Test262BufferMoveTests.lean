import Test262BufferMove
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferMove.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Move

def trial (s : String) : Option Move.Result := do
  let .ok ts := lex s | none
  run true (← parse ts)

def checksSource (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => (parse ts).any check

def slots (s n : String) := "assert.sameValue(" ++ s ++ "," ++ n ++ ",'test');"
def alloc (args : String) := "var source=new ArrayBuffer(" ++ args ++ ");"
def init := "var sourceArray=new Uint8Array(source);"
def fill := "sourceArray[0]=255;sourceArray[1]=9;"
def moving (name n : String) := "var dest=source." ++ name ++ "(" ++ n ++ ");"
def transferred := "assert.throws(TypeError,function(){source.slice();});"
def detached := slots "source.byteLength" "0" ++ transferred
def expected (n : String) := slots "dest.byteLength" n
def full (r n m : String) :=
  slots "dest.resizable" r ++ expected n ++ slots "dest.maxByteLength" m
def view := "var destArray=new Uint8Array(dest);"
def atByte (i n : String) := slots ("destArray[" ++ i ++ "]") n
def first := view ++ atByte "0" "255"
def whole := first ++ atByte "1" "9"
def grown := whole ++ atByte "2" "0"
def fixed := alloc "2" ++ init ++ fill
def resizable := alloc "2,{maxByteLength:4}" ++ init ++ fill
def move (n : String) := moving "transfer" n ++ detached
def fix (n : String) := moving "transferToFixedLength" n ++ detached

example : trial (resizable ++ move "3" ++ full "true" "3" "4" ++ grown) =
    some ⟨.detached (some 4),.array 3 (some 4)⟩ := by kernel_rfl
example : trial (resizable ++ fix "" ++ full "false" "2" "2" ++ whole) =
    some ⟨.detached (some 4),.array 2 none⟩ := by kernel_rfl
example : trial (fixed ++ move "1" ++ expected "1" ++ first) =
    some ⟨.detached none,.array 1 none⟩ := by kernel_rfl
example : trial (fixed ++ fix "0" ++ full "false" "0" "0") =
    some ⟨.detached none,.array 0 none⟩ := by kernel_rfl
example : trial (resizable ++ move "0" ++ full "true" "0" "4") =
    some ⟨.detached (some 4),.array 0 (some 4)⟩ := by kernel_rfl
example : trial (fixed ++ fix "" ++ full "false" "2" "2" ++ whole) =
    some ⟨.detached none,.array 2 none⟩ := by kernel_rfl

#guard checksSource (alloc "0" ++ init ++ move "1" ++ expected "1" ++ view ++ atByte "0" "0")
#guard checksSource (fixed ++ move "3" ++ expected "3" ++ grown)
#guard checksSource (fixed ++ fix "3" ++ expected "3" ++ grown)
#guard checksSource (resizable ++ fix "3" ++ full "false" "3" "3" ++ grown)
#guard checksSource (resizable ++ move "1" ++ full "true" "1" "4" ++ first)
#guard checksSource (fixed ++ move "" ++ full "false" "2" "2" ++ whole)
#guard checksSource (resizable ++ move "" ++ full "true" "2" "4" ++ whole)
#guard checksSource (alloc "2,{maxByteLength:2}" ++ init ++ fill ++ fix "3" ++
  full "false" "3" "3" ++ grown)
#guard !checksSource (alloc "2,{maxByteLength:2}" ++ init ++ fill ++ move "3" ++
  full "true" "3" "2" ++ grown)
#guard !checksSource (alloc "2,{maxByteLength:1}" ++ init ++ fill ++ fix "1" ++ expected "1" ++ first)
#guard !checksSource (fixed ++ move "3" ++ expected "3" ++ whole ++ atByte "2" "1")
#guard !checksSource (fixed ++ move "3" ++ expected "3" ++ whole)
#guard !checksSource (fixed ++ move "3" ++ expected "3" ++ grown ++ atByte "3" "0")
#guard !checksSource (fixed ++ move "3" ++ expected "2" ++ grown)
#guard !checksSource (fixed ++ move "3" ++ expected "3" ++ whole ++ atByte "1" "0")
#guard !checksSource (fixed ++ fix "0" ++ expected "0" ++ view)
#guard !checksSource (fixed ++ fix "" ++ expected "0")
#guard !checksSource (resizable ++ fix "3" ++ full "true" "3" "4" ++ grown)
#guard !checksSource (resizable ++ move "3" ++ full "true" "3" "3" ++ grown)
#guard !checksSource (resizable ++ move "3" ++ full "false" "3" "4" ++ grown)
#guard !checksSource (resizable ++ move "3" ++ expected "3" ++ view ++ atByte "0" "9" ++
  atByte "1" "255" ++ atByte "2" "0")
#guard !checksSource (fixed ++ moving "transfer" "0" ++ expected "0")
#guard !checksSource (fixed ++ moving "transfer" "0" ++ slots "source.byteLength" "2" ++
  transferred ++ expected "0")
#guard !checksSource (fixed ++ moving "transfer" "0" ++ slots "source.byteLength" "0" ++
  "assert.throws(TypeError,function(){dest.slice();});" ++ expected "0")
#guard !checksSource (fixed ++ moving "slice" "0" ++ detached ++ expected "0")
#guard !checksSource (fixed ++ move "foo()" ++ expected "0")
#guard !checksSource (fixed ++ move "-1" ++ expected "0")
#guard !checksSource (fixed ++ move "0" ++ expected "0" ++ "x();")
#guard !checksSource (alloc "2" ++ init ++ "sourceArray[0]=1;" ++ move "0" ++ expected "0")
#guard !checksSource (alloc "2" ++ init ++ "sourceArray[0]=1;sourceArray[0]=2;" ++ move "0" ++ expected "0")
#guard !checksSource (alloc "1" ++ init ++ "sourceArray[0]=256;" ++ move "0" ++ expected "0")
#guard !checksSource (alloc "1" ++ init ++ "sourceArray[0]=-1;" ++ move "0" ++ expected "0")


end JsProof.Test262.BufferMove.Tests

#print axioms JsProof.Objects.Buffers.Move.Method
#print axioms JsProof.Objects.Buffers.Move.Method.name
#print axioms JsProof.Objects.Buffers.Move.Method.keep
#print axioms JsProof.Objects.Buffers.Move.Result
#print axioms JsProof.Objects.Buffers.Move.perform
#print axioms JsProof.Objects.Buffers.Move.Performed
#print axioms JsProof.Objects.Buffers.Move.performed_iff
#print axioms JsProof.Objects.Buffers.Move.Performed.detached
#print axioms JsProof.Objects.Buffers.Move.Performed.destination
#print axioms JsProof.Objects.Buffers.Move.copied
#print axioms JsProof.Objects.Buffers.Move.Copy
#print axioms JsProof.Objects.Buffers.Move.copy_bytes
#print axioms JsProof.Objects.Buffers.Move.Copy.determined
#print axioms JsProof.Objects.Buffers.Move.Copy.sameBytes
#print axioms JsProof.Objects.Buffers.Move.arrayView
#print axioms JsProof.Objects.Buffers.Move.live
#print axioms JsProof.Objects.Buffers.Move.live_length
#print axioms JsProof.Objects.Buffers.Move.gone
#print axioms JsProof.Objects.Buffers.Move.lane
#print axioms JsProof.Objects.Buffers.Move.lane_read
#print axioms JsProof.Objects.Buffers.Move.write
#print axioms JsProof.Objects.Buffers.Move.write_stores
#print axioms JsProof.Objects.Buffers.Move.paint
#print axioms JsProof.Objects.Buffers.Move.Painted
#print axioms JsProof.Objects.Buffers.Move.paint_sound
#print axioms JsProof.Objects.Buffers.Move.Painted.earlier
#print axioms JsProof.Objects.Buffers.Move.Painted.head
#print axioms JsProof.Objects.Buffers.Move.entry
#print axioms JsProof.Objects.Buffers.Move.entry_bound
#print axioms JsProof.Objects.Buffers.Move.Painted.at_offset
#print axioms JsProof.Objects.Buffers.Move.peek
#print axioms JsProof.Objects.Buffers.Move.Copy.index
#print axioms JsProof.Test262.BufferMove.lex
#print axioms JsProof.Test262.BufferMove.Program
#print axioms JsProof.Test262.BufferMove.Read.view
#print axioms JsProof.Test262.BufferMove.Read.writes
#print axioms JsProof.Test262.BufferMove.Read.move
#print axioms JsProof.Test262.BufferMove.Read.property
#print axioms JsProof.Test262.BufferMove.Read.expect
#print axioms JsProof.Test262.BufferMove.Read.bytesOut
#print axioms JsProof.Test262.BufferMove.Read.destination
#print axioms JsProof.Test262.BufferMove.parse
#print axioms JsProof.Test262.BufferMove.HeapImage
#print axioms JsProof.Test262.BufferMove.HeapImage.after
#print axioms JsProof.Test262.BufferMove.HeapImage.target
#print axioms JsProof.Test262.BufferMove.source
#print axioms JsProof.Test262.BufferMove.prepare
#print axioms JsProof.Test262.BufferMove.Formed
#print axioms JsProof.Test262.BufferMove.prepare_iff
#print axioms JsProof.Test262.BufferMove.Formed.sizes
#print axioms JsProof.Test262.BufferMove.Formed.placed
#print axioms JsProof.Test262.BufferMove.Formed.byte
#print axioms JsProof.Test262.BufferMove.Formed.padded
#print axioms JsProof.Test262.BufferMove.byteMatch
#print axioms JsProof.Test262.BufferMove.byteMatch_iff
#print axioms JsProof.Test262.BufferMove.readBytes
#print axioms JsProof.Test262.BufferMove.Seen
#print axioms JsProof.Test262.BufferMove.readBytes_iff
#print axioms JsProof.Test262.BufferMove.Seen.at_offset
#print axioms JsProof.Test262.BufferMove.sliceDenied
#print axioms JsProof.Test262.BufferMove.checks
#print axioms JsProof.Test262.BufferMove.Checked
#print axioms JsProof.Test262.BufferMove.sliceDenied_iff
#print axioms JsProof.Test262.BufferMove.checks_iff
#print axioms JsProof.Test262.BufferMove.run
#print axioms JsProof.Test262.BufferMove.Runs
#print axioms JsProof.Test262.BufferMove.run_iff
#print axioms JsProof.Test262.BufferMove.Runs.extent
#print axioms JsProof.Test262.BufferMove.encoded
#print axioms JsProof.Test262.BufferMove.Runs.retained
#print axioms JsProof.Test262.BufferMove.Runs.zeroed
#print axioms JsProof.Test262.BufferMove.succeeds
#print axioms JsProof.Test262.BufferMove.check
#print axioms JsProof.Test262.BufferMove.Effects
#print axioms JsProof.Test262.BufferMove.succeeds_iff
#print axioms JsProof.Test262.BufferMove.check_iff
#print axioms JsProof.Test262.BufferMove.Pass
#print axioms JsProof.Test262.BufferMove.pass_both
#print axioms JsProof.Test262.BufferMove.pass_sloppy
#print axioms JsProof.Test262.BufferMove.pass_strict
#print axioms JsProof.Test262.BufferMove.replay
#print axioms JsProof.Test262.BufferMove.Pass.observations
