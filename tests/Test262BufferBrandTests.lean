import Test262BufferBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferBrand.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers



open JsProof.Objects.Buffers.Lock

def synth (p : Program) : Runtime.Tokens := (Read.terms p).map (fun l => ⟨l,false⟩)
def succeedsOn (m : Method) (g : Group) (helper : Bool) : Bool := Id.run do
  let p : Program := ⟨m,g⟩
  return match parse (synth p) with
    | none => false
    | some q => decide (p = q) && approved helper q

example : succeedsOn .getter .primitives false = true := by kernel_rfl
example : succeedsOn .slice .objects true = true := by kernel_rfl
example : succeedsOn .transfer .shared true = true := by kernel_rfl
example : succeedsOn .transfer .primitives true = true := by kernel_rfl
example : succeedsOn .slice .shared false = false := by kernel_rfl
#guard succeedsOn .getter .objects false
#guard succeedsOn .getter .shared false
#guard succeedsOn .slice .shared true
#guard succeedsOn .slice .primitives true
#guard succeedsOn .transfer .objects true
#guard !succeedsOn .getter .shared true

def callWith (b : Option Buffer) (m : Method) :=
  invoke (S := List String)
    ⟨fun _ t => (.normal .undef,t ++ ["start"]),fun _ t => (.typeError,t ++ ["length"])⟩
    m b ["before"]
example : callWith (lookup (.object 8)) .transfer = (.typeError,["before"]) := by kernel_rfl
example : callWith (lookup (.object 10)) .transfer =
    (.typeError,["before","length"]) := by kernel_rfl
example : callWith (lookup (.object 12)) .slice = (.typeError,["before"]) := by kernel_rfl
example : callWith (lookup (.object 11)) .slice =
    (.normal .undef,["before","start"]) := by kernel_rfl
example : callWith (some ⟨.detached none,false⟩) .slice =
    (.typeError,["before"]) := by kernel_rfl
example : callWith (some ⟨.detached none,false⟩) .transfer =
    (.typeError,["before","length"]) := by kernel_rfl
example : callWith (some ⟨.detached none,false⟩) .getter =
    (.normal (flagValue false),["before"]) := by kernel_rfl
example : callWith (some ⟨.array 1 none,true⟩) .getter =
    (.normal (flagValue true),["before"]) := by kernel_rfl
example : attempt .slice (.borrow (.object 11)) = none := by kernel_rfl
example : attempt .getter (.borrow (.object 12)) =
    some ⟨.borrow (.object 12),.object 12,[],.shared⟩ := by kernel_rfl
example : attempt .transfer .direct = some ⟨.direct,.undef,[.object 15],.slot⟩ := by kernel_rfl
example : (Program.mk .getter .objects).count = 9 := by kernel_rfl
example : (Program.mk .slice .primitives).count = 19 := by kernel_rfl
example : (Program.mk .transfer .shared).count = 3 := by kernel_rfl

def matchesOnly (src : String) (xs : Read.Parts) :=
  match lex src with
  | .error _ => false
  | .ok ts => match Read.take false xs ts with | some [] => true | _ => false
def bad (xs : Runtime.Tokens) := (parse xs).isNone
def sample := synth ⟨.slice,.objects⟩
#guard matchesOnly "i++" [.word "i",.increment]
#guard !matchesOnly "i/*\n*/++" [.word "i",.increment]
#guard !matchesOnly "return\n0" [.word "return",.number 0]
#guard matchesOnly "typeof Symbol === 'undefined'||!Symbol.for?undefined:1"
  [.word "typeof",.word "Symbol",.same,Read.txt "undefined",.word "||",.bang,
   .word "Symbol",.dot,.word "for",.word "?",.word "undefined",.colon,.number 1]
#guard matchesOnly "var fn = ArrayBuffer.prototype.transferToImmutable;\nassert.sameValue(typeof fn,'function','Method must exist.');" (Read.head .transfer)
#guard matchesOnly "for(var i=0;i<badReceivers.length;i++) {var label=badReceivers[i][0]; var value=badReceivers[i][1];" (Read.loop .objects)
#guard bad (sample.drop 1)
#guard bad (sample ++ [⟨.semi,false⟩])
#guard bad (sample.map fun t => if t.lexeme = .word "call" then ⟨.word "apply",false⟩ else t)
#guard bad (sample.map fun t => if t.lexeme = .word "TypeError" then ⟨.word "RangeError",false⟩ else t)
#guard bad (sample.map fun t => if t.lexeme = .increment then ⟨.increment,true⟩ else t)
#guard bad (sample.filter fun t => t.lexeme != .word "compareArray")

-- On the fully equipped host all rows are pairs. Only the getter conditionally skips one.
def front := "for(var i=0;i<badReceivers.length;i++){"
def reads := "var label=badReceivers[i][0]; var value=badReceivers[i][1];"
def skipping := "if(!badReceivers[i])continue;"
example : matchesOnly (front ++ reads) (Read.loop .primitives .slice) = true := by kernel_rfl
example : matchesOnly (front ++ reads) (Read.loop .primitives .transfer) = true := by kernel_rfl
example : matchesOnly (front ++ skipping ++ reads)
    (Read.loop .primitives .getter) = true := by kernel_rfl
#guard !matchesOnly (front ++ reads) (Read.loop .primitives .getter)
#guard !matchesOnly (front ++ skipping ++ reads) (Read.loop .primitives .slice)
#guard !matchesOnly (front ++ skipping ++ reads) (Read.loop .primitives .transfer)
#guard !matchesOnly (front ++ "continue;" ++ reads) (Read.loop .primitives .transfer)


end JsProof.Test262.BufferBrand.Tests

#print axioms JsProof.Objects.Buffers.Lock.Buffer
#print axioms JsProof.Objects.Buffers.Lock.Buffer.valid
#print axioms JsProof.Objects.Buffers.Lock.ofBlock
#print axioms JsProof.Objects.Buffers.Lock.physical_valid
#print axioms JsProof.Objects.Buffers.Lock.Method
#print axioms JsProof.Objects.Buffers.Lock.Method.name
#print axioms JsProof.Objects.Buffers.Lock.Method.title
#print axioms JsProof.Objects.Buffers.Lock.Method.arity
#print axioms JsProof.Objects.Buffers.Lock.Refusal
#print axioms JsProof.Objects.Buffers.Lock.Start
#print axioms JsProof.Objects.Buffers.Lock.enter
#print axioms JsProof.Objects.Buffers.Lock.Entered
#print axioms JsProof.Objects.Buffers.Lock.enter_iff
#print axioms JsProof.Objects.Buffers.Lock.matches_brand
#print axioms JsProof.Objects.Buffers.Lock.Coercions
#print axioms JsProof.Objects.Buffers.Lock.invoke
#print axioms JsProof.Objects.Buffers.Lock.before_conversion
#print axioms JsProof.Objects.Buffers.Lock.immutable_read
#print axioms JsProof.Objects.Buffers.Lock.detached_order
#print axioms JsProof.Test262.BufferBrand.Group
#print axioms JsProof.Test262.BufferBrand.Program
#print axioms JsProof.Test262.BufferBrand.Program.helper
#print axioms JsProof.Test262.BufferBrand.proto
#print axioms JsProof.Test262.BufferBrand.callee
#print axioms JsProof.Test262.BufferBrand.inheritedCall
#print axioms JsProof.Test262.BufferBrand.field
#print axioms JsProof.Test262.BufferBrand.initial
#print axioms JsProof.Test262.BufferBrand.lookup
#print axioms JsProof.Test262.BufferBrand.viewed
#print axioms JsProof.Test262.BufferBrand.no_forward
#print axioms JsProof.Test262.BufferBrand.arguments
#print axioms JsProof.Test262.BufferBrand.Origin
#print axioms JsProof.Test262.BufferBrand.Origin.receiver
#print axioms JsProof.Test262.BufferBrand.Group.inputs
#print axioms JsProof.Test262.BufferBrand.Group.attempts
#print axioms JsProof.Test262.BufferBrand.Program.count
#print axioms JsProof.Test262.BufferBrand.call
#print axioms JsProof.Test262.BufferBrand.extract
#print axioms JsProof.Test262.BufferBrand.prepare
#print axioms JsProof.Test262.BufferBrand.extracted
#print axioms JsProof.Test262.BufferBrand.call_lookup
#print axioms JsProof.Test262.BufferBrand.accessed_prototype
#print axioms JsProof.Test262.BufferBrand.Observation
#print axioms JsProof.Test262.BufferBrand.Attempt
#print axioms JsProof.Test262.BufferBrand.attempt
#print axioms JsProof.Test262.BufferBrand.attempt_iff
#print axioms JsProof.Test262.BufferBrand.Attempt.rejects
#print axioms JsProof.Test262.BufferBrand.Reference
#print axioms JsProof.Test262.BufferBrand.reference
#print axioms JsProof.Test262.BufferBrand.collect
#print axioms JsProof.Test262.BufferBrand.Attempts
#print axioms JsProof.Test262.BufferBrand.collect_iff
#print axioms JsProof.Test262.BufferBrand.Attempts.order
#print axioms JsProof.Test262.BufferBrand.Attempts.each
#print axioms JsProof.Test262.BufferBrand.run
#print axioms JsProof.Test262.BufferBrand.Runs
#print axioms JsProof.Test262.BufferBrand.run_iff
#print axioms JsProof.Test262.BufferBrand.Runs.uniform
#print axioms JsProof.Test262.BufferBrand.extra
#print axioms JsProof.Test262.BufferBrand.scan
#print axioms JsProof.Test262.BufferBrand.lex
#print axioms JsProof.Test262.BufferBrand.Scanned
#print axioms JsProof.Test262.BufferBrand.scan_sound
#print axioms JsProof.Test262.BufferBrand.scanned
#print axioms JsProof.Test262.BufferBrand.Read.txt
#print axioms JsProof.Test262.BufferBrand.Read.take
#print axioms JsProof.Test262.BufferBrand.Read.consumed
#print axioms JsProof.Test262.BufferBrand.Read.Parts
#print axioms JsProof.Test262.BufferBrand.Read.ab
#print axioms JsProof.Test262.BufferBrand.Read.ref
#print axioms JsProof.Test262.BufferBrand.Read.label
#print axioms JsProof.Test262.BufferBrand.Read.head
#print axioms JsProof.Test262.BufferBrand.Read.reset
#print axioms JsProof.Test262.BufferBrand.Read.hook
#print axioms JsProof.Test262.BufferBrand.Read.declared
#print axioms JsProof.Test262.BufferBrand.Read.setup
#print axioms JsProof.Test262.BufferBrand.Read.row
#print axioms JsProof.Test262.BufferBrand.Read.objectRows
#print axioms JsProof.Test262.BufferBrand.Read.feature
#print axioms JsProof.Test262.BufferBrand.Read.primitiveRows
#print axioms JsProof.Test262.BufferBrand.Read.values
#print axioms JsProof.Test262.BufferBrand.Read.target
#print axioms JsProof.Test262.BufferBrand.Read.loop
#print axioms JsProof.Test262.BufferBrand.Read.args
#print axioms JsProof.Test262.BufferBrand.Read.borrowed
#print axioms JsProof.Test262.BufferBrand.Read.throws
#print axioms JsProof.Test262.BufferBrand.Read.empty
#print axioms JsProof.Test262.BufferBrand.Read.iteration
#print axioms JsProof.Test262.BufferBrand.Read.extra
#print axioms JsProof.Test262.BufferBrand.Read.suite
#print axioms JsProof.Test262.BufferBrand.Read.terms
#print axioms JsProof.Test262.BufferBrand.Read.method
#print axioms JsProof.Test262.BufferBrand.Read.group
#print axioms JsProof.Test262.BufferBrand.parse
#print axioms JsProof.Test262.BufferBrand.parsed
#print axioms JsProof.Test262.BufferBrand.succeeds
#print axioms JsProof.Test262.BufferBrand.check
#print axioms JsProof.Test262.BufferBrand.Effects
#print axioms JsProof.Test262.BufferBrand.succeeds_iff
#print axioms JsProof.Test262.BufferBrand.check_iff
#print axioms JsProof.Test262.BufferBrand.approved
#print axioms JsProof.Test262.BufferBrand.Verified
#print axioms JsProof.Test262.BufferBrand.verified
#print axioms JsProof.Test262.BufferBrand.Verified.replay
#print axioms JsProof.Test262.BufferBrand.Verified.complete
