import Test262BufferConversions
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferConversions.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Lock

def row (x : Atom) (y : Int) : Entry := ⟨none,⟨x,y⟩,false⟩

def small (f : Family) : Program := ⟨f,[
    ⟨some .direct,⟨.decimal true 0 none,0⟩,false⟩,
    row .nil 0, row (.text "0x1") 1, row (.flag true) 1,
    ⟨some .fractions,⟨.decimal false 2 (some 9),2⟩,false⟩]⟩

def signed : Program := ⟨.slice,[
    ⟨some .negatives,⟨.decimal true 9 (some 7),-9⟩,false⟩,
    row .nan 0,row (.infinity false) 32,row (.infinity true) 0,
    ⟨some .clamped,⟨.decimal false (2^53) none,32⟩,true⟩]⟩

example : (resolve .transfer ⟨.decimal true 0 none,0⟩).isSome = true := by kernel_rfl
example : (resolve .slice ⟨.decimal true 2 (some 9),-2⟩).isSome = true := by kernel_rfl
example : (resolve .slice ⟨.decimal false (2^53) none,32⟩).isSome = true := by kernel_rfl
example : (resolve .transfer ⟨.text "+.12e2",12⟩).isSome = true := by kernel_rfl
example : (resolve .transfer ⟨.text "0x00_ff",0⟩).isSome = true := by kernel_rfl
example : (resolve .transfer ⟨.nan,0⟩).isSome = true := by kernel_rfl
example : (resolve .slice ⟨.infinity true,0⟩).isSome = true := by kernel_rfl

example : allowed .transfer (row (.text "3.14") 4) = false := by kernel_rfl
example : allowed .slice (row (.decimal true 9 (some 8)) (-10)) = false := by kernel_rfl
example : allowed .slice (row (.decimal false 0 (some 10)) 0) = false := by kernel_rfl
example : allowed .transfer (row (.decimal true 1 none) 1) = false := by kernel_rfl
example : allowed .transfer (row (.text "1\";f();") 0) = false := by kernel_rfl
example : allowed .transfer (row (.text "\\n") 0) = false := by kernel_rfl
example : allowed .transfer (row (.text "\n") 0) = false := by kernel_rfl
example : sized ⟨.slice,[row .nan 0]⟩ = false := by kernel_rfl
example : (small .slice).nChecks = 624 := by kernel_rfl
example : (small .transfer).nChecks = 97 := by kernel_rfl
example : Emit.entry .slice (row (.decimal true 1 (some 9)) (-1)) false =
    ["  [-1.9, -1],"] := by kernel_rfl
example : Emit.record (Form.exotic.after .stop (Form.fallback.after .start [])) =
  "[\"start.valueOf\", \"start.toString\", \"end[Symbol.toPrimitive](number)\"]" := by kernel_rfl

theorem transfer_runs : Runs (small .transfer) := runs (by kernel_rfl)
theorem matrix_runs : Runs (small .slice) := runs (by kernel_rfl)

theorem suppress (other : Window.Hook Trace) :
    Window.slice (Lock.receiver 32 none) (Arg.thrower.hook .bad) other [] =
    some (.error customErr,Lock.receiver 32 none,[]) :=
  Rejects.thrown.low other

theorem box_error :
    transfer .immutable (Lock.receiver 8 none)
      (Arg.input .fallback (.object 4)).convert [] =
    some (⟨Lock.receiver 8 none,.error typeErr⟩,
      [(.length,.valueOf),(.length,.toString)]) :=
  RejectedLength.abrupt (.invalid (.exhausted .fallback (.inl rfl)))

theorem exotic_error :
    transfer .immutable (Lock.receiver 8 none)
      (Arg.input .exotic (.object 4)).convert [] =
    some (⟨Lock.receiver 8 none,.error typeErr⟩,[(.length,.exotic)]) :=
  RejectedLength.abrupt (.invalid (.exhausted .exotic (.inr rfl)))

theorem range_error :
    transfer .immutable (Lock.receiver 8 none)
      (Arg.input .direct (.primitive (.text (surround (Outside.limit.text))))).convert [] =
    some (⟨Lock.receiver 8 none,.error .range⟩,[]) :=
  RejectedLength.abrupt (.text .limit)

#guard accepted (render signed)
#guard accepted (render (small .slice))
#guard accepted (render (small .transfer))
#guard (read (render signed)) == some signed
#guard !(accepted (render { signed with family := .transfer }))
#guard !(accepted (render { signed with rows := signed.rows.take 3 }))
#guard !(accepted (render { signed with rows := row (.text "0b10") 3 :: signed.rows }))
#guard !(accepted (render { signed with rows := row (.text "0\"+\"1") 1 :: signed.rows }))
#guard !(accepted (render signed ++ "\n"))
#guard !(accepted (render signed ++ "0;"))
#guard !(accepted ((render signed).replace "valueOf" "toString"))
#guard !(accepted ((render signed).replace "new Uint8Array(dest)" "new Uint8Array(source)"))
#guard !(accepted ((render signed).replace "goodInputs.length" "3"))
#guard !(accepted ((render signed).replace "calls.push" "calls.unshift"))
#guard !(accepted ((render signed).replace "rawBad, objGood" "objGood, rawBad"))
#guard !(accepted ((render signed).replace "CustomError" "TypeError"))
#guard !(accepted ((render (small .transfer)).replace "RangeError" "TypeError"))
#guard !(accepted ((render (small .transfer)).replace ".byteLength" ".maxByteLength"))
#guard !(accepted ((render (small .transfer)).replace "Symbol.toPrimitive(number)" "Symbol.toPrimitive(string)"))


end JsProof.Test262.BufferConversions.Tests

#print axioms JsProof.Test262.BufferConversions.Side
#print axioms JsProof.Test262.BufferConversions.Method
#print axioms JsProof.Test262.BufferConversions.Form
#print axioms JsProof.Test262.BufferConversions.Trace
#print axioms JsProof.Test262.BufferConversions.Form.after
#print axioms JsProof.Test262.BufferConversions.Form.receiver
#print axioms JsProof.Test262.BufferConversions.Form.heap
#print axioms JsProof.Test262.BufferConversions.codec
#print axioms JsProof.Test262.BufferConversions.called
#print axioms JsProof.Test262.BufferConversions.ops
#print axioms JsProof.Test262.BufferConversions.numeric
#print axioms JsProof.Test262.BufferConversions.primitive
#print axioms JsProof.Test262.BufferConversions.converted
#print axioms JsProof.Test262.BufferConversions.exhausted
#print axioms JsProof.Test262.BufferConversions.throwing
#print axioms JsProof.Test262.BufferConversions.thrown
#print axioms JsProof.Test262.BufferConversions.Family
#print axioms JsProof.Test262.BufferConversions.Atom
#print axioms JsProof.Test262.BufferConversions.safe
#print axioms JsProof.Test262.BufferConversions.Atom.read
#print axioms JsProof.Test262.BufferConversions.safe_text
#print axioms JsProof.Test262.BufferConversions.Row
#print axioms JsProof.Test262.BufferConversions.spaces
#print axioms JsProof.Test262.BufferConversions.surround
#print axioms JsProof.Test262.BufferConversions.spellNumber
#print axioms JsProof.Test262.BufferConversions.padding
#print axioms JsProof.Test262.BufferConversions.padded_negative_zero
#print axioms JsProof.Test262.BufferConversions.offset
#print axioms JsProof.Test262.BufferConversions.valid
#print axioms JsProof.Test262.BufferConversions.Resolved
#print axioms JsProof.Test262.BufferConversions.same
#print axioms JsProof.Test262.BufferConversions.resolve
#print axioms JsProof.Test262.BufferConversions.ResolvedBy
#print axioms JsProof.Test262.BufferConversions.resolve_iff
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.padded_text
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.transfers
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.clamps
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.bound
#print axioms JsProof.Test262.BufferConversions.Arg
#print axioms JsProof.Test262.BufferConversions.Arg.number
#print axioms JsProof.Test262.BufferConversions.typeErr
#print axioms JsProof.Test262.BufferConversions.customErr
#print axioms JsProof.Test262.BufferConversions.asLength
#print axioms JsProof.Test262.BufferConversions.asBound
#print axioms JsProof.Test262.BufferConversions.Arg.convert
#print axioms JsProof.Test262.BufferConversions.Arg.hook
#print axioms JsProof.Test262.BufferConversions.Uses
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.obtained
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.read_bound
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.read_length
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.moved
#print axioms JsProof.Test262.BufferConversions.ResolvedBy.moved_all
#print axioms JsProof.Test262.BufferConversions.branch
#print axioms JsProof.Test262.BufferConversions.expected
#print axioms JsProof.Test262.BufferConversions.branch_ok
#print axioms JsProof.Test262.BufferConversions.count_exact
#print axioms JsProof.Test262.BufferConversions.portion
#print axioms JsProof.Test262.BufferConversions.bounds_exact
#print axioms JsProof.Test262.BufferConversions.reference
#print axioms JsProof.Test262.BufferConversions.reference_exact
#print axioms JsProof.Test262.BufferConversions.reference_schedule
#print axioms JsProof.Test262.BufferConversions.sliced
#print axioms JsProof.Test262.BufferConversions.same_contents
#print axioms JsProof.Test262.BufferConversions.Invalid
#print axioms JsProof.Test262.BufferConversions.Invalid.raw
#print axioms JsProof.Test262.BufferConversions.Outside
#print axioms JsProof.Test262.BufferConversions.Outside.number
#print axioms JsProof.Test262.BufferConversions.Outside.text
#print axioms JsProof.Test262.BufferConversions.Outside.beyond
#print axioms JsProof.Test262.BufferConversions.Rejects
#print axioms JsProof.Test262.BufferConversions.Rejects.result
#print axioms JsProof.Test262.BufferConversions.Rejects.hook
#print axioms JsProof.Test262.BufferConversions.RejectedLength
#print axioms JsProof.Test262.BufferConversions.RejectedLength.result
#print axioms JsProof.Test262.BufferConversions.RejectedLength.abrupt
#print axioms JsProof.Test262.BufferConversions.Rejects.low
#print axioms JsProof.Test262.BufferConversions.Rejects.high
#print axioms JsProof.Test262.BufferConversions.Heading
#print axioms JsProof.Test262.BufferConversions.Entry
#print axioms JsProof.Test262.BufferConversions.Program
#print axioms JsProof.Test262.BufferConversions.allowed
#print axioms JsProof.Test262.BufferConversions.Within
#print axioms JsProof.Test262.BufferConversions.sized
#print axioms JsProof.Test262.BufferConversions.check
#print axioms JsProof.Test262.BufferConversions.Rows
#print axioms JsProof.Test262.BufferConversions.allowed_iff
#print axioms JsProof.Test262.BufferConversions.rows_iff
#print axioms JsProof.Test262.BufferConversions.Rows.at_entry
#print axioms JsProof.Test262.BufferConversions.Rows.at_index
#print axioms JsProof.Test262.BufferConversions.Rows.partner
#print axioms JsProof.Test262.BufferConversions.check_iff
#print axioms JsProof.Test262.BufferConversions.Sheet
#print axioms JsProof.Test262.BufferConversions.empty
#print axioms JsProof.Test262.BufferConversions.prepend
#print axioms JsProof.Test262.BufferConversions.Packet
#print axioms JsProof.Test262.BufferConversions.Packet.program
#print axioms JsProof.Test262.BufferConversions.Packet.checked
#print axioms JsProof.Test262.BufferConversions.transferForms
#print axioms JsProof.Test262.BufferConversions.sliceForms
#print axioms JsProof.Test262.BufferConversions.padded
#print axioms JsProof.Test262.BufferConversions.Program.nChecks
#print axioms JsProof.Test262.BufferConversions.printable
#print axioms JsProof.Test262.BufferConversions.padded_literal
#print axioms JsProof.Test262.BufferConversions.pad_iff
#print axioms JsProof.Test262.BufferConversions.whitespace_literal
#print axioms JsProof.Test262.BufferConversions.Filled
#print axioms JsProof.Test262.BufferConversions.make32
#print axioms JsProof.Test262.BufferConversions.filled_byte
#print axioms JsProof.Test262.BufferConversions.fresh_same
#print axioms JsProof.Test262.BufferConversions.GoodLength
#print axioms JsProof.Test262.BufferConversions.GoodPair
#print axioms JsProof.Test262.BufferConversions.Transfers
#print axioms JsProof.Test262.BufferConversions.Slices
#print axioms JsProof.Test262.BufferConversions.Runs
#print axioms JsProof.Test262.BufferConversions.pair
#print axioms JsProof.Test262.BufferConversions.runs
#print axioms JsProof.Test262.BufferConversions.runs_iff
#print axioms JsProof.Test262.BufferConversions.Emit.Lines
#print axioms JsProof.Test262.BufferConversions.Emit.quote
#print axioms JsProof.Test262.BufferConversions.Emit.sign
#print axioms JsProof.Test262.BufferConversions.Emit.atom
#print axioms JsProof.Test262.BufferConversions.Emit.heading
#print axioms JsProof.Test262.BufferConversions.Emit.entry
#print axioms JsProof.Test262.BufferConversions.Emit.table
#print axioms JsProof.Test262.BufferConversions.Emit.intro
#print axioms JsProof.Test262.BufferConversions.Emit.indent
#print axioms JsProof.Test262.BufferConversions.Emit.whitespace
#print axioms JsProof.Test262.BufferConversions.Emit.invalid
#print axioms JsProof.Test262.BufferConversions.Emit.symbolGuard
#print axioms JsProof.Test262.BufferConversions.Emit.title
#print axioms JsProof.Test262.BufferConversions.Emit.logItem
#print axioms JsProof.Test262.BufferConversions.Emit.record
#print axioms JsProof.Test262.BufferConversions.Emit.exhausted
#print axioms JsProof.Test262.BufferConversions.Emit.lengthLoop
#print axioms JsProof.Test262.BufferConversions.Emit.lengthCall
#print axioms JsProof.Test262.BufferConversions.Emit.plainLength
#print axioms JsProof.Test262.BufferConversions.Emit.switchLength
#print axioms JsProof.Test262.BufferConversions.Emit.boxedLength
#print axioms JsProof.Test262.BufferConversions.Emit.boxedLengths
#print axioms JsProof.Test262.BufferConversions.Emit.lengths
#print axioms JsProof.Test262.BufferConversions.Emit.transferBody
#print axioms JsProof.Test262.BufferConversions.Emit.loadPair
#print axioms JsProof.Test262.BufferConversions.Emit.pairs
#print axioms JsProof.Test262.BufferConversions.Emit.referenceSetup
#print axioms JsProof.Test262.BufferConversions.Emit.plainPairs
#print axioms JsProof.Test262.BufferConversions.Emit.ordinaryEndpoint
#print axioms JsProof.Test262.BufferConversions.Emit.chooseEndpoints
#print axioms JsProof.Test262.BufferConversions.Emit.boxedPair
#print axioms JsProof.Test262.BufferConversions.Emit.boxedPairs
#print axioms JsProof.Test262.BufferConversions.Emit.rejectPair
#print axioms JsProof.Test262.BufferConversions.Emit.pairFailures
#print axioms JsProof.Test262.BufferConversions.Emit.sliceBody
#print axioms JsProof.Test262.BufferConversions.render
#print axioms JsProof.Test262.BufferConversions.Read.split
#print axioms JsProof.Test262.BufferConversions.Read.number
#print axioms JsProof.Test262.BufferConversions.Read.sign
#print axioms JsProof.Test262.BufferConversions.Read.integer
#print axioms JsProof.Test262.BufferConversions.Read.atom
#print axioms JsProof.Test262.BufferConversions.Read.headings
#print axioms JsProof.Test262.BufferConversions.Read.entry
#print axioms JsProof.Test262.BufferConversions.Read.rows
#print axioms JsProof.Test262.BufferConversions.Read.locate
#print axioms JsProof.Test262.BufferConversions.read
#print axioms JsProof.Test262.BufferConversions.read_verified
#print axioms JsProof.Test262.BufferConversions.Pass
#print axioms JsProof.Test262.BufferConversions.pass_both
#print axioms JsProof.Test262.BufferConversions.Pass.replay
#print axioms JsProof.Test262.BufferConversions.pass_of_read
#print axioms JsProof.Test262.BufferConversions.accepted
#print axioms JsProof.Test262.BufferConversions.accepted_iff
#print axioms JsProof.Test262.BufferConversions.Tests.transfer_runs
#print axioms JsProof.Test262.BufferConversions.Tests.matrix_runs
#print axioms JsProof.Test262.BufferConversions.Tests.suppress
#print axioms JsProof.Test262.BufferConversions.Tests.box_error
#print axioms JsProof.Test262.BufferConversions.Tests.exotic_error
#print axioms JsProof.Test262.BufferConversions.Tests.range_error
