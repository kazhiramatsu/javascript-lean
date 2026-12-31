import Test262SmTypedRelative
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedRelative.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open JsProof.Test262
def one : List Datum := [.number (.ofNat 1)]
example : respond one .negZero = some (.number (.ofNat 1)) := by kernel_rfl
example : respond one .nan = some (.number (.ofNat 1)) := by kernel_rfl
example : respond one .posInfinity = some .undef := by kernel_rfl
example : respond one .negInfinity = some .undef := by kernel_rfl
example : respond one (.ofInt (-1)) = some (.number (.ofNat 1)) := by kernel_rfl
example : respond one (.ofInt (-2)) = some .undef := by kernel_rfl
example : respond [] (.ofNat 0) = some .undef := by kernel_rfl
example : Query.check one ⟨.posZero,.undef⟩ = false := by kernel_rfl
example : index [⟨.minus,false⟩,⟨.word "NaN",false⟩] = none := by kernel_rfl
example : query [⟨.word "undefined",false⟩] = none := by kernel_rfl
example : block 2 [] = none := by kernel_rfl
example : parse [] = none := by kernel_rfl

def source := "var otherGlobal=$262.createRealm().global;\nfor(var constructor of anyTypedArrayConstructors){\nassert.sameValue(constructor.prototype.at.length,1);\nassert.sameValue(new constructor([8]).at(0),8);\nassert.sameValue(new constructor([8]).at(1),undefined);\nassert.sameValue(new constructor([]).at(0),undefined);\nassert.sameValue(new constructor([]).at(3),undefined);\nassert.sameValue(new constructor([]).at(-1),undefined);\nassert.sameValue(new constructor([7,8]).at(-2),7);\nassert.sameValue(new constructor([7,8]).at(-3),undefined);\nassert.sameValue(new constructor([7,8]).at(0),7);\nassert.sameValue(new constructor([7,8]).at(1),8);\nassert.sameValue(new constructor([7,8]).at(2),undefined);\nassert.sameValue(new constructor([7,8]).at(3),undefined);\nassert.sameValue(new constructor([7,8]).at(4),undefined);\nassert.sameValue(new constructor([7,8]).at(NaN),7);\nassert.sameValue(new constructor([7,8]).at(-Infinity),undefined);\nassert.sameValue(new constructor([7,8]).at(Infinity),undefined);\nvar at=otherGlobal[constructor.name].prototype.at;\nassert.sameValue(at.call(new constructor([8,3]),-1),3);\nvar invalidReceivers=[undefined,null,1,false,\"\",Symbol(),[],{},/./,new Proxy(new constructor(),{})];\ninvalidReceivers.forEach(invalidReceiver=>{\nassert.throws(TypeError,()=>{constructor.prototype.at.call(invalidReceiver);},\"Assert that 'at' fails if this value is not a TypedArray\");\n});\nassert.sameValue(Object.defineProperty(new constructor([1]),\"length\",{get(){throw new Error(\"access\");}}).at(-1),1);\n}"
elab "atControl%" : term => do
  let .ok ts := lex source | throwError "invalid synthetic relative tokens"
  let some p := parse ts | throwError "invalid synthetic relative program"
  return Lean.toExpr (ts,p)
def inputs : Runtime.Tokens × Program := atControl%
example : lex source = .ok inputs.1 := by kernel_rfl
example : parse inputs.1 = some inputs.2 := by kernel_rfl
theorem partarity : inputs.2.arity = entry.arity := by kernel_rfl
theorem partfirst : Site.check inputs.2.first 2 = true := by kernel_rfl
theorem partsecond : Site.check inputs.2.second 3 = true := by kernel_rfl
theorem partthird : Site.check inputs.2.third 10 = true := by kernel_rfl
theorem partacross : Site.check inputs.2.across 1 = true := by kernel_rfl
theorem partlast : Site.check inputs.2.last 1 = true := by kernel_rfl
theorem evaluated : approved inputs.2 = true :=
  assembled partarity partfirst partsecond partthird partacross partlast
example : inputs.2.third.check 9 = false := by kernel_rfl
example : approved {inputs.2 with arity:=2} = false := by kernel_rfl


end JsProof.Test262.SmTypedRelative.Tests

#print axioms JsProof.Test262.SmTypedRelative.entry
#print axioms JsProof.Test262.SmTypedRelative.method
#print axioms JsProof.Test262.SmTypedRelative.Query
#print axioms JsProof.Test262.SmTypedRelative.ops
#print axioms JsProof.Test262.SmTypedRelative.respond
#print axioms JsProof.Test262.SmTypedRelative.lookup
#print axioms JsProof.Test262.SmTypedRelative.Query.check
#print axioms JsProof.Test262.SmTypedRelative.evaluated
#print axioms JsProof.Test262.SmTypedRelative.upper
#print axioms JsProof.Test262.SmTypedRelative.negative
#print axioms JsProof.Test262.SmTypedRelative.infinitely_large
#print axioms JsProof.Test262.SmTypedRelative.nan_zero
#print axioms JsProof.Test262.SmTypedRelative.Site
#print axioms JsProof.Test262.SmTypedRelative.Site.input
#print axioms JsProof.Test262.SmTypedRelative.Site.check
#print axioms JsProof.Test262.SmTypedRelative.Good
#print axioms JsProof.Test262.SmTypedRelative.site_iff
#print axioms JsProof.Test262.SmTypedRelative.Completed
#print axioms JsProof.Test262.SmTypedRelative.completed
#print axioms JsProof.Test262.SmTypedRelative.Program
#print axioms JsProof.Test262.SmTypedRelative.approved
#print axioms JsProof.Test262.SmTypedRelative.Checks
#print axioms JsProof.Test262.SmTypedRelative.checks_iff
#print axioms JsProof.Test262.SmTypedRelative.Passed
#print axioms JsProof.Test262.SmTypedRelative.Hostile
#print axioms JsProof.Test262.SmTypedRelative.hostile
#print axioms JsProof.Test262.SmTypedRelative.Task
#print axioms JsProof.Test262.SmTypedRelative.task
#print axioms JsProof.Test262.SmTypedRelative.Runs
#print axioms JsProof.Test262.SmTypedRelative.approved_iff
#print axioms JsProof.Test262.SmTypedRelative.each
#print axioms JsProof.Test262.SmTypedRelative.piece
#print axioms JsProof.Test262.SmTypedRelative.scheme
#print axioms JsProof.Test262.SmTypedRelative.lex
#print axioms JsProof.Test262.SmTypedRelative.index
#print axioms JsProof.Test262.SmTypedRelative.expect
#print axioms JsProof.Test262.SmTypedRelative.query
#print axioms JsProof.Test262.SmTypedRelative.direct
#print axioms JsProof.Test262.SmTypedRelative.literal
#print axioms JsProof.Test262.SmTypedRelative.rest
#print axioms JsProof.Test262.SmTypedRelative.block
#print axioms JsProof.Test262.SmTypedRelative.parse
#print axioms JsProof.Test262.SmTypedRelative.assembled
#print axioms JsProof.Test262.SmTypedRelative.Pass
#print axioms JsProof.Test262.SmTypedRelative.verified
#print axioms JsProof.Test262.SmTypedRelative.Pass.replay
#print axioms JsProof.Test262.SmTypedRelative.Tests.partarity
#print axioms JsProof.Test262.SmTypedRelative.Tests.partfirst
#print axioms JsProof.Test262.SmTypedRelative.Tests.partsecond
#print axioms JsProof.Test262.SmTypedRelative.Tests.partthird
#print axioms JsProof.Test262.SmTypedRelative.Tests.partacross
#print axioms JsProof.Test262.SmTypedRelative.Tests.partlast
#print axioms JsProof.Test262.SmTypedRelative.Tests.evaluated
