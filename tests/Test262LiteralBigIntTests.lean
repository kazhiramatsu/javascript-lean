import Test262LiteralBigInt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralBigInt.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

theorem adjacent : label 9007199254740993 = some (GeneratorMeta.ascii "9007199254740993") ∧
    label 9007199254740992 = some (GeneratorMeta.ascii "9007199254740992") :=
  ⟨by kernel_rfl,by kernel_rfl⟩

def body := "let o={0n:false};assert.sameValue(o['0'],false);o={2n(){return 'x';}};assert.sameValue(o['2'](),'x');class C{3n(){return 'y';}}let c=new C();assert.sameValue(c['3'](),'y');let {42n:a}={'42':'v'};assert.sameValue(a,'v');"

theorem different : test body = true := by kernel_rfl

theorem more : test (body ++ "o=1n;") = false := by kernel_rfl

def supported (s : String) := match lex s with
  | .ok _ => true
  | .error _ => false

theorem missingSuffix : supported "11" = false := by kernel_rfl
theorem leadingZero : supported "01n" = false := by kernel_rfl
theorem identifier : supported "12n_" = false := by kernel_rfl
theorem malformed : supported "42nn" = false := by kernel_rfl
theorem separatedSuffix : supported "1/**/n" = false := by kernel_rfl
theorem decimal : supported "1.0n" = false := by kernel_rfl

def model : Program := ⟨0,false,[48],false,⟨2,[120],[50],[120]⟩,⟨3,[121],[51],[121]⟩,
  42,[52,50],[118],[118]⟩

theorem wrongField : check {model with via := [49]} = false := by kernel_rfl
theorem roundDown : check {model with field := 9007199254740993, via := GeneratorMeta.ascii "9007199254740992"} = false := by kernel_rfl
theorem wrongName : check {model with derivedRead := {model.derivedRead with via := [50]}} = false :=
  by kernel_rfl
theorem wrongBody : check {model with ordinary := {model.ordinary with body := [121]}} = false :=
  by kernel_rfl
theorem wrongBinding : check {model with pattern := 24} = false := by kernel_rfl
theorem wrongExpectation : check {model with bound := [120]} = false := by kernel_rfl

end JsProof.Test262.LiteralBigInt.Tests

#print axioms JsProof.Test262.LiteralBigInt.Tokens
#print axioms JsProof.Test262.LiteralBigInt.V
#print axioms JsProof.Test262.LiteralBigInt.nonempty
#print axioms JsProof.Test262.LiteralBigInt.Canonical
#print axioms JsProof.Test262.LiteralBigInt.label
#print axioms JsProof.Test262.LiteralBigInt.label_iff
#print axioms JsProof.Test262.LiteralBigInt.injective
#print axioms JsProof.Test262.LiteralBigInt.separated
#print axioms JsProof.Test262.LiteralBigInt.Lex.Input
#print axioms JsProof.Test262.LiteralBigInt.Lex.Part
#print axioms JsProof.Test262.LiteralBigInt.Lex.splitDigits
#print axioms JsProof.Test262.LiteralBigInt.Lex.finish
#print axioms JsProof.Test262.LiteralBigInt.Lex.exactValue
#print axioms JsProof.Test262.LiteralBigInt.Lex.read
#print axioms JsProof.Test262.LiteralBigInt.Lex.scan
#print axioms JsProof.Test262.LiteralBigInt.lex
#print axioms JsProof.Test262.LiteralBigInt.Method
#print axioms JsProof.Test262.LiteralBigInt.Program
#print axioms JsProof.Test262.LiteralBigInt.Read.flag
#print axioms JsProof.Test262.LiteralBigInt.Read.field
#print axioms JsProof.Test262.LiteralBigInt.Read.method
#print axioms JsProof.Test262.LiteralBigInt.Read.script
#print axioms JsProof.Test262.LiteralBigInt.parse
#print axioms JsProof.Test262.LiteralBigInt.Store
#print axioms JsProof.Test262.LiteralBigInt.initial
#print axioms JsProof.Test262.LiteralBigInt.text
#print axioms JsProof.Test262.LiteralBigInt.bit
#print axioms JsProof.Test262.LiteralBigInt.define
#print axioms JsProof.Test262.LiteralBigInt.defined
#print axioms JsProof.Test262.LiteralBigInt.read
#print axioms JsProof.Test262.LiteralBigInt.ordinary_get
#print axioms JsProof.Test262.LiteralBigInt.create
#print axioms JsProof.Test262.LiteralBigInt.created
#print axioms JsProof.Test262.LiteralBigInt.classBase
#print axioms JsProof.Test262.LiteralBigInt.construct
#print axioms JsProof.Test262.LiteralBigInt.constructed
#print axioms JsProof.Test262.LiteralBigInt.slot
#print axioms JsProof.Test262.LiteralBigInt.createMethod
#print axioms JsProof.Test262.LiteralBigInt.createdMethod
#print axioms JsProof.Test262.LiteralBigInt.Call
#print axioms JsProof.Test262.LiteralBigInt.invoke
#print axioms JsProof.Test262.LiteralBigInt.dispatched
#print axioms JsProof.Test262.LiteralBigInt.doMethod
#print axioms JsProof.Test262.LiteralBigInt.doClass
#print axioms JsProof.Test262.LiteralBigInt.arrived
#print axioms JsProof.Test262.LiteralBigInt.objectDispatch
#print axioms JsProof.Test262.LiteralBigInt.classDispatch
#print axioms JsProof.Test262.LiteralBigInt.Evaluation
#print axioms JsProof.Test262.LiteralBigInt.field
#print axioms JsProof.Test262.LiteralBigInt.binding
#print axioms JsProof.Test262.LiteralBigInt.execute
#print axioms JsProof.Test262.LiteralBigInt.firstKey
#print axioms JsProof.Test262.LiteralBigInt.extracted
#print axioms JsProof.Test262.LiteralBigInt.Ordered
#print axioms JsProof.Test262.LiteralBigInt.execute_iff
#print axioms JsProof.Test262.LiteralBigInt.receivers
#print axioms JsProof.Test262.LiteralBigInt.probes
#print axioms JsProof.Test262.LiteralBigInt.Runs
#print axioms JsProof.Test262.LiteralBigInt.succeeds
#print axioms JsProof.Test262.LiteralBigInt.succeeds_iff
#print axioms JsProof.Test262.LiteralBigInt.observed
#print axioms JsProof.Test262.LiteralBigInt.check
#print axioms JsProof.Test262.LiteralBigInt.Effects
#print axioms JsProof.Test262.LiteralBigInt.check_iff
#print axioms JsProof.Test262.LiteralBigInt.Pass
#print axioms JsProof.Test262.LiteralBigInt.pass_both
#print axioms JsProof.Test262.LiteralBigInt.replay
#print axioms JsProof.Test262.LiteralBigInt.Tests.adjacent
#print axioms JsProof.Test262.LiteralBigInt.Tests.different
#print axioms JsProof.Test262.LiteralBigInt.Tests.more
#print axioms JsProof.Test262.LiteralBigInt.Tests.missingSuffix
#print axioms JsProof.Test262.LiteralBigInt.Tests.leadingZero
#print axioms JsProof.Test262.LiteralBigInt.Tests.identifier
#print axioms JsProof.Test262.LiteralBigInt.Tests.malformed
#print axioms JsProof.Test262.LiteralBigInt.Tests.separatedSuffix
#print axioms JsProof.Test262.LiteralBigInt.Tests.decimal
#print axioms JsProof.Test262.LiteralBigInt.Tests.wrongField
#print axioms JsProof.Test262.LiteralBigInt.Tests.roundDown
#print axioms JsProof.Test262.LiteralBigInt.Tests.wrongName
#print axioms JsProof.Test262.LiteralBigInt.Tests.wrongBody
#print axioms JsProof.Test262.LiteralBigInt.Tests.wrongBinding
#print axioms JsProof.Test262.LiteralBigInt.Tests.wrongExpectation
