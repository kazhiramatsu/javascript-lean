import Test262ForOfTyped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Typed.Tests

def accepts {α β : Type} (d : Profile α β) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match d.read ts with
    | some p => d.check p
    | none => false
  | .error _ => false


def trial (kind expected assignment shift : String) :=
  "var iterationCount=0;var array=new " ++ kind ++ "([7,8,9,10]);" ++
  "var first=7;var second=" ++ expected ++ ";var third=9;var fourth=10;" ++
  "for(var x of array){assert.sameValue(x,first);" ++ shift ++ assignment ++
  "iterationCount+=1;}assert.sameValue(iterationCount,4);"

def moves := "first=second;second=third;third=fourth;fourth=null;"

theorem read_after_write :
    accepts profile (trial "Float32Array" "67" "array[1]=67;" moves) = true := by kernel_rfl

theorem stale :
    accepts profile (trial "Int8Array" "8" "array[1]=67;" moves) = false := by kernel_rfl

theorem unchanged :
    accepts profile (trial "Uint8ClampedArray" "8" "" moves) = true := by kernel_rfl

theorem range :
    accepts profile (trial "Uint8Array" "8" "array[4]=8;" moves) = false := by kernel_rfl

theorem wrong_queue :
    accepts profile (trial "Uint16Array" "8" ""
      "first=third;second=third;third=fourth;fourth=null;") = false := by kernel_rfl

theorem too_large :
    accepts profile (trial "Int8Array" "200" "array[1]=200;" moves) = false := by kernel_rfl

theorem other_constructor :
    accepts profile (trial "BigInt64Array" "8" "" moves) = false := by kernel_rfl

theorem unknown_constructor :
    accepts profile (trial "NewInt8Array" "8" "" moves) = false := by kernel_rfl

theorem no_tail :
    accepts profile ((trial "Float32Array" "8" "" moves) ++ "array[1]=0;") = false :=
  by kernel_rfl

theorem no_future_write :
    accepts profile (trial "Float64Array" "8" "array[0]=91;" moves) = true := by kernel_rfl

theorem float_example : supported .float32 64 = true := by kernel_rfl

theorem clamp_example : supported .clamped 64 = true := by kernel_rfl


end JsProof.Test262.ForOf.Typed.Tests

#print axioms JsProof.Test262.ForOf.Typed.datum
#print axioms JsProof.Test262.ForOf.Typed.supported
#print axioms JsProof.Test262.ForOf.Typed.converted
#print axioms JsProof.Test262.ForOf.Typed.array
#print axioms JsProof.Test262.ForOf.Typed.allocation
#print axioms JsProof.Test262.ForOf.Typed.live
#print axioms JsProof.Test262.ForOf.Typed.Writes
#print axioms JsProof.Test262.ForOf.Typed.write_exists
#print axioms JsProof.Test262.ForOf.Typed.apart
#print axioms JsProof.Test262.ForOf.Typed.Writes.distinct
#print axioms JsProof.Test262.ForOf.Typed.Writes.exact
#print axioms JsProof.Test262.ForOf.Typed.cell
#print axioms JsProof.Test262.ForOf.Typed.change
#print axioms JsProof.Test262.ForOf.Typed.change_length
#print axioms JsProof.Test262.ForOf.Typed.cell_length
#print axioms JsProof.Test262.ForOf.Typed.no_cell
#print axioms JsProof.Test262.ForOf.Typed.read_change
#print axioms JsProof.Test262.ForOf.Typed.read_distinct
#print axioms JsProof.Test262.ForOf.Typed.Initialization
#print axioms JsProof.Test262.ForOf.Typed.Mirrors
#print axioms JsProof.Test262.ForOf.Typed.allocate_bytes
#print axioms JsProof.Test262.ForOf.Typed.Initialization.earlier
#print axioms JsProof.Test262.ForOf.Typed.Initialization.each
#print axioms JsProof.Test262.ForOf.Typed.initialized
#print axioms JsProof.Test262.ForOf.Typed.Mirrors.changed
#print axioms JsProof.Test262.ForOf.Typed.Edit
#print axioms JsProof.Test262.ForOf.Typed.applyEdit
#print axioms JsProof.Test262.ForOf.Typed.allowed
#print axioms JsProof.Test262.ForOf.Typed.Action
#print axioms JsProof.Test262.ForOf.Typed.update
#print axioms JsProof.Test262.ForOf.Typed.Program
#print axioms JsProof.Test262.ForOf.Typed.Program.safe
#print axioms JsProof.Test262.ForOf.Typed.State
#print axioms JsProof.Test262.ForOf.Typed.Program.start
#print axioms JsProof.Test262.ForOf.Typed.pull
#print axioms JsProof.Test262.ForOf.Typed.State.advance
#print axioms JsProof.Test262.ForOf.Typed.executeBody
#print axioms JsProof.Test262.ForOf.Typed.engine
#print axioms JsProof.Test262.ForOf.Typed.Program.eval
#print axioms JsProof.Test262.ForOf.Typed.Program.valid
#print axioms JsProof.Test262.ForOf.Typed.fetched
#print axioms JsProof.Test262.ForOf.Typed.successful
#print axioms JsProof.Test262.ForOf.Typed.execution
#print axioms JsProof.Test262.ForOf.Typed.Queue
#print axioms JsProof.Test262.ForOf.Typed.queue
#print axioms JsProof.Test262.ForOf.Typed.Queue.shift
#print axioms JsProof.Test262.ForOf.Typed.projected
#print axioms JsProof.Test262.ForOf.Typed.ByteRun
#print axioms JsProof.Test262.ForOf.Typed.simulate
#print axioms JsProof.Test262.ForOf.Typed.ByteRun.count
#print axioms JsProof.Test262.ForOf.Typed.ByteRun.consumed
#print axioms JsProof.Test262.ForOf.Typed.ByteRun.framed
#print axioms JsProof.Test262.ForOf.Typed.choose
#print axioms JsProof.Test262.ForOf.Typed.chosen
#print axioms JsProof.Test262.ForOf.Typed.field
#print axioms JsProof.Test262.ForOf.Typed.name
#print axioms JsProof.Test262.ForOf.Typed.declared
#print axioms JsProof.Test262.ForOf.Typed.assignment
#print axioms JsProof.Test262.ForOf.Typed.shift
#print axioms JsProof.Test262.ForOf.Typed.decode
#print axioms JsProof.Test262.ForOf.Typed.read
#print axioms JsProof.Test262.ForOf.Typed.four
#print axioms JsProof.Test262.ForOf.Typed.profile
#print axioms JsProof.Test262.ForOf.Typed.Realized
#print axioms JsProof.Test262.ForOf.Typed.realized
#print axioms JsProof.Test262.ForOf.Typed.checked
#print axioms JsProof.Test262.ForOf.Typed.visible_on_next
#print axioms JsProof.Test262.ForOf.Typed.Tests.read_after_write
#print axioms JsProof.Test262.ForOf.Typed.Tests.stale
#print axioms JsProof.Test262.ForOf.Typed.Tests.unchanged
#print axioms JsProof.Test262.ForOf.Typed.Tests.range
#print axioms JsProof.Test262.ForOf.Typed.Tests.wrong_queue
#print axioms JsProof.Test262.ForOf.Typed.Tests.too_large
#print axioms JsProof.Test262.ForOf.Typed.Tests.other_constructor
#print axioms JsProof.Test262.ForOf.Typed.Tests.unknown_constructor
#print axioms JsProof.Test262.ForOf.Typed.Tests.no_tail
#print axioms JsProof.Test262.ForOf.Typed.Tests.no_future_write
#print axioms JsProof.Test262.ForOf.Typed.Tests.float_example
#print axioms JsProof.Test262.ForOf.Typed.Tests.clamp_example
