import Test262SmTypedLocate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedLocate.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open JsProof.Test262

def signed : Query := ⟨[.number .nan,.number .posZero,.number .negZero],.literal .negZero,none,.ofNat 1⟩
def find : Query := ⟨[.number (.ofNat 3),.number (.ofNat 3)],.literal (.ofNat 3),none,.ofNat 1⟩
example : signed.test false .float32 = true := by kernel_rfl
example : signed.test false .clamped = false := by kernel_rfl
example : signed.test true .float16 = false := by kernel_rfl
example : find.test true .uint8 = true := by kernel_rfl
example : ({find with offset := some .undef} : Query).test true .uint8 = false := by kernel_rfl
example : ({find with answer := .negZero} : Query).test false .int8 = false := by kernel_rfl
example : ({find with offset := some .undef,answer:=.posZero} : Query).test true .uint8 = true := by kernel_rfl
example : ({find with search:=.literal .nan,answer:=.ofInt (-1)} : Query).test false .float32 = true := by kernel_rfl

def probe (last : Bool) (r : Route) (s : String) :=
  ((lex s).toOption.bind (query last r)).isSome
example : probe true .omitted "assert.sameValue(new constructor([5]).lastIndexOf(5,undefined),0);" = false := by kernel_rfl
example : probe true .explicit "assert.sameValue(new constructor([5]).lastIndexOf(5),0);" = false := by kernel_rfl
example : probe true .half "assert.sameValue(new constructor([.9]).lastIndexOf(Math.trunc(.9)),0);" = false := by kernel_rfl
example : probe true .half "assert.sameValue(new constructor([.9]).lastIndexOf(Math.f16round(.9)),0);" = true := by kernel_rfl
example : probe false .direct "assert.sameValue(new constructor([1]).lastIndexOf(1),0);" = false := by kernel_rfl



example : Route.active .float16 .half = true := by kernel_rfl
example : Route.active .uint16 .half = false := by kernel_rfl
example : Route.active .float64 .double = true := by kernel_rfl
example : Route.active .float32 .double = false := by kernel_rfl
example : (branch 2 [⟨.word "if",false⟩,⟨.lp,false⟩,⟨.word "constructor",false⟩,
      ⟨.dot,false⟩,⟨.word "BYTES_PER_ELEMENT",false⟩,⟨.same,false⟩,
      ⟨.number 4,false⟩,⟨.rp,false⟩,⟨.lc,false⟩]).isSome = false := by kernel_rfl

def decimalNeedle := (Decimal.ofParts false 2 (-1)).getD Number.nan
def unconverted : Query := ⟨[.number decimalNeedle],.literal decimalNeedle,none,.ofInt (-1)⟩
example : unconverted.test false .float16 = true := by kernel_rfl
example : unconverted.test false .float64 = false := by kernel_rfl
example : ({unconverted with search:=.half decimalNeedle} : Query).test true .float16 = false := by kernel_rfl
example : ({unconverted with search:=.single decimalNeedle} : Query).test true .float16 = true := by kernel_rfl
example : parse [] = none := by kernel_rfl

end JsProof.Test262.SmTypedLocate.Tests

#print axioms JsProof.Test262.SmTypedLocate.entry
#print axioms JsProof.Test262.SmTypedLocate.method
#print axioms JsProof.Test262.SmTypedLocate.Term
#print axioms JsProof.Test262.SmTypedLocate.Term.value
#print axioms JsProof.Test262.SmTypedLocate.Evaluates
#print axioms JsProof.Test262.SmTypedLocate.evaluated
#print axioms JsProof.Test262.SmTypedLocate.Query
#print axioms JsProof.Test262.SmTypedLocate.Query.arg
#print axioms JsProof.Test262.SmTypedLocate.Query.args
#print axioms JsProof.Test262.SmTypedLocate.Query.call
#print axioms JsProof.Test262.SmTypedLocate.Query.test
#print axioms JsProof.Test262.SmTypedLocate.logical
#print axioms JsProof.Test262.SmTypedLocate.stored
#print axioms JsProof.Test262.SmTypedLocate.Found
#print axioms JsProof.Test262.SmTypedLocate.found
#print axioms JsProof.Test262.SmTypedLocate.Guarded
#print axioms JsProof.Test262.SmTypedLocate.guard_call
#print axioms JsProof.Test262.SmTypedLocate.Route
#print axioms JsProof.Test262.SmTypedLocate.Route.filtered
#print axioms JsProof.Test262.SmTypedLocate.Route.active
#print axioms JsProof.Test262.SmTypedLocate.Item
#print axioms JsProof.Test262.SmTypedLocate.Item.check
#print axioms JsProof.Test262.SmTypedLocate.Valid
#print axioms JsProof.Test262.SmTypedLocate.check_iff
#print axioms JsProof.Test262.SmTypedLocate.Block
#print axioms JsProof.Test262.SmTypedLocate.basics
#print axioms JsProof.Test262.SmTypedLocate.addon
#print axioms JsProof.Test262.SmTypedLocate.decimal
#print axioms JsProof.Test262.SmTypedLocate.shape
#print axioms JsProof.Test262.SmTypedLocate.metadata
#print axioms JsProof.Test262.SmTypedLocate.valid
#print axioms JsProof.Test262.SmTypedLocate.Qualified
#print axioms JsProof.Test262.SmTypedLocate.valid_iff
#print axioms JsProof.Test262.SmTypedLocate.AdmitsQuery
#print axioms JsProof.Test262.SmTypedLocate.run_item
#print axioms JsProof.Test262.SmTypedLocate.Section
#print axioms JsProof.Test262.SmTypedLocate.Outer
#print axioms JsProof.Test262.SmTypedLocate.outer
#print axioms JsProof.Test262.SmTypedLocate.Filtered
#print axioms JsProof.Test262.SmTypedLocate.filtered
#print axioms JsProof.Test262.SmTypedLocate.Program
#print axioms JsProof.Test262.SmTypedLocate.approved
#print axioms JsProof.Test262.SmTypedLocate.eligible
#print axioms JsProof.Test262.SmTypedLocate.each
#print axioms JsProof.Test262.SmTypedLocate.selected_loop
#print axioms JsProof.Test262.SmTypedLocate.Executed
#print axioms JsProof.Test262.SmTypedLocate.executed
#print axioms JsProof.Test262.SmTypedLocate.Runs
#print axioms JsProof.Test262.SmTypedLocate.approved_iff
#print axioms JsProof.Test262.SmTypedLocate.rest
#print axioms JsProof.Test262.SmTypedLocate.checkAt
#print axioms JsProof.Test262.SmTypedLocate.allAt
#print axioms JsProof.Test262.SmTypedLocate.prior
#print axioms JsProof.Test262.SmTypedLocate.assemble
#print axioms JsProof.Test262.SmTypedLocate.both
#print axioms JsProof.Test262.SmTypedLocate.piece
#print axioms JsProof.Test262.SmTypedLocate.scheme
#print axioms JsProof.Test262.SmTypedLocate.lex
#print axioms JsProof.Test262.SmTypedLocate.number
#print axioms JsProof.Test262.SmTypedLocate.datum
#print axioms JsProof.Test262.SmTypedLocate.term
#print axioms JsProof.Test262.SmTypedLocate.beginCall
#print axioms JsProof.Test262.SmTypedLocate.endCall
#print axioms JsProof.Test262.SmTypedLocate.column
#print axioms JsProof.Test262.SmTypedLocate.offset
#print axioms JsProof.Test262.SmTypedLocate.invoke
#print axioms JsProof.Test262.SmTypedLocate.query
#print axioms JsProof.Test262.SmTypedLocate.group
#print axioms JsProof.Test262.SmTypedLocate.width
#print axioms JsProof.Test262.SmTypedLocate.branch
#print axioms JsProof.Test262.SmTypedLocate.Head
#print axioms JsProof.Test262.SmTypedLocate.basic
#print axioms JsProof.Test262.SmTypedLocate.split
#print axioms JsProof.Test262.SmTypedLocate.extra
#print axioms JsProof.Test262.SmTypedLocate.End
#print axioms JsProof.Test262.SmTypedLocate.hostile
#print axioms JsProof.Test262.SmTypedLocate.Narrow
#print axioms JsProof.Test262.SmTypedLocate.narrow
#print axioms JsProof.Test262.SmTypedLocate.build
#print axioms JsProof.Test262.SmTypedLocate.block
#print axioms JsProof.Test262.SmTypedLocate.parse
#print axioms JsProof.Test262.SmTypedLocate.parsed_block
#print axioms JsProof.Test262.SmTypedLocate.parsed
#print axioms JsProof.Test262.SmTypedLocate.Pass
#print axioms JsProof.Test262.SmTypedLocate.verified
#print axioms JsProof.Test262.SmTypedLocate.Pass.replay
