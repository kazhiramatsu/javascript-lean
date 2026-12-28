import Test262ChainKey
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainKey.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def client (gap expected : String) :=
  "const arr=[2,4];const obj={a:'aa',b:{val:9},c(arg1){return arg1*5;},arr:[4,8]};" ++
  "const i=0;assert.sameValue(4,arr?.[i+1]);assert.sameValue('aa',obj?.a);" ++
  "const fn=(arg1,arg2)" ++ gap ++ "=>{return arg1+arg2;}\nassert.sameValue(9,fn?.(7,2));" ++
  "assert.sameValue(8,obj?.arr[i+1]);assert.sameValue(9,obj?.b.val);" ++
  "assert.sameValue(" ++ expected ++ ",obj?.c(3));"

example : accepts (client "/**/" "15") = true := by kernel_rfl

def byDecimal (w d : Nat) :=
  (evaluate ChainFlow.initial (.decimal w d)).bind (fun pair => ChainFlow.keyOf pair.1)

example : byDecimal 1 1 = some (GeneratorMeta.key "1.1") := by kernel_rfl

example : accepts (client "/*\n*/" "15") = false := by kernel_rfl
example : accepts (client " " "14") = false := by kernel_rfl
example : accepts (client " " "15" ++ "fn();") = false := by kernel_rfl
example : lex "obj?.\\u{61}" = lex "obj?.a" := by kernel_rfl
example : lex "obj?.l\\u0065ngth" = lex "obj?.length" := by kernel_rfl
example : lex "obj?.\\u0061z" = lex "obj?.az" := by kernel_rfl

def lexable (body : String) : Bool :=
  match lex body with | .ok _ => true | .error _ => false

example : lexable "obj?.\\u0031" = false := by kernel_rfl
example : lexable "obj?.\\u{110000}" = false := by kernel_rfl
example : lexable "obj?.\\uD800" = false := by kernel_rfl
example : lexable "obj?.\\u002E" = false := by kernel_rfl
example : lexable "const \\u0062=0;" = false := by kernel_rfl
example : lexable "obj?.5" = false := by kernel_rfl
example : write (start ChainFlow.initial 4 6) 3 (GeneratorMeta.num 3) (GeneratorMeta.num 1) =
    none := by kernel_rfl
example : write (start ChainFlow.initial 4 6) 3 (GeneratorMeta.str "length")
    (GeneratorMeta.num 1) = none := by kernel_rfl
example : index ChainFlow.initial ⟨[.empty,.lit .null],.divide 6 3⟩ =
    some (.normal (GeneratorMeta.num 2),(ChainFlow.fresh ChainFlow.initial []).2) :=
  by kernel_rfl


end JsProof.Test262.ChainKey.Tests

#print axioms JsProof.Test262.ChainKey.Scanner.other
#print axioms JsProof.Test262.ChainKey.Scanner.piece
#print axioms JsProof.Test262.ChainKey.Scanner.follows
#print axioms JsProof.Test262.ChainKey.Scanner.scan
#print axioms JsProof.Test262.ChainKey.Scanner.decoded
#print axioms JsProof.Test262.ChainKey.Scanner.same_field
#print axioms JsProof.Test262.ChainKey.lex
#print axioms JsProof.Test262.ChainKey.Term
#print axioms JsProof.Test262.ChainKey.evaluate
#print axioms JsProof.Test262.ChainKey.decimal_key
#print axioms JsProof.Test262.ChainKey.KeyExpr
#print axioms JsProof.Test262.ChainKey.ignoreLeft
#print axioms JsProof.Test262.ChainKey.Evaluated
#print axioms JsProof.Test262.ChainKey.ignoreLeft_iff
#print axioms JsProof.Test262.ChainKey.index
#print axioms JsProof.Test262.ChainKey.index_iff
#print axioms JsProof.Test262.ChainKey.discarded_object
#print axioms JsProof.Test262.ChainKey.write
#print axioms JsProof.Test262.ChainKey.writes
#print axioms JsProof.Test262.ChainKey.array_compatible
#print axioms JsProof.Test262.ChainKey.array
#print axioms JsProof.Test262.ChainKey.start
#print axioms JsProof.Test262.ChainKey.literal
#print axioms JsProof.Test262.ChainKey.assign
#print axioms JsProof.Test262.ChainKey.assigned
#print axioms JsProof.Test262.ChainKey.Named
#print axioms JsProof.Test262.ChainKey.Named.fields
#print axioms JsProof.Test262.ChainKey.Setup
#print axioms JsProof.Test262.ChainKey.prepare
#print axioms JsProof.Test262.ChainKey.declareArrow
#print axioms JsProof.Test262.ChainKey.numberResult
#print axioms JsProof.Test262.ChainKey.invoke
#print axioms JsProof.Test262.ChainKey.Part
#print axioms JsProof.Test262.ChainKey.ops
#print axioms JsProof.Test262.ChainKey.arrow_call
#print axioms JsProof.Test262.ChainKey.multiply_method
#print axioms JsProof.Test262.ChainKey.Query
#print axioms JsProof.Test262.ChainKey.Operation
#print axioms JsProof.Test262.ChainKey.Program
#print axioms JsProof.Test262.ChainKey.probe
#print axioms JsProof.Test262.ChainKey.step
#print axioms JsProof.Test262.ChainKey.Done
#print axioms JsProof.Test262.ChainKey.step_iff
#print axioms JsProof.Test262.ChainKey.execute
#print axioms JsProof.Test262.ChainKey.Sequence
#print axioms JsProof.Test262.ChainKey.execute_iff
#print axioms JsProof.Test262.ChainKey.mixedEvents
#print axioms JsProof.Test262.ChainKey.observed
#print axioms JsProof.Test262.ChainKey.check
#print axioms JsProof.Test262.ChainKey.Effects
#print axioms JsProof.Test262.ChainKey.check_iff
#print axioms JsProof.Test262.ChainKey.computed_allocation
#print axioms JsProof.Test262.ChainKey.Read.pair
#print axioms JsProof.Test262.ChainKey.Read.arrayDecl
#print axioms JsProof.Test262.ChainKey.Read.assign
#print axioms JsProof.Test262.ChainKey.Read.field
#print axioms JsProof.Test262.ChainKey.Read.named
#print axioms JsProof.Test262.ChainKey.Read.three
#print axioms JsProof.Test262.ChainKey.Read.update
#print axioms JsProof.Test262.ChainKey.Read.objectHead
#print axioms JsProof.Test262.ChainKey.Read.escaped
#print axioms JsProof.Test262.ChainKey.Read.decimal
#print axioms JsProof.Test262.ChainKey.Read.term
#print axioms JsProof.Test262.ChainKey.Read.comma
#print axioms JsProof.Test262.ChainKey.Read.keyed
#print axioms JsProof.Test262.ChainKey.Read.property
#print axioms JsProof.Test262.ChainKey.Read.namedObject
#print axioms JsProof.Test262.ChainKey.Read.computed
#print axioms JsProof.Test262.ChainKey.Read.answer
#print axioms JsProof.Test262.ChainKey.Read.finish
#print axioms JsProof.Test262.ChainKey.Read.offset
#print axioms JsProof.Test262.ChainKey.Read.arrow
#print axioms JsProof.Test262.ChainKey.Read.invoke
#print axioms JsProof.Test262.ChainKey.Read.member
#print axioms JsProof.Test262.ChainKey.Read.mixed
#print axioms JsProof.Test262.ChainKey.Read.script
#print axioms JsProof.Test262.ChainKey.parse
#print axioms JsProof.Test262.ChainKey.parse_iff
#print axioms JsProof.Test262.ChainKey.Pass
#print axioms JsProof.Test262.ChainKey.pass_both
#print axioms JsProof.Test262.ChainKey.replay
#print axioms JsProof.Test262.ChainKey.Pass.effects
