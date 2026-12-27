import Test262TypedArrayChecks

/-! Closed concrete typed-array scripts. Keep constructor selection,
the requested exception, the prototype compared and all descriptor
expectations independent. The two descriptor helper forms must end
the script and must act on one object/key pair. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TypedArrayConcrete
open Objects TypedArrays TypedArrayBrands TypedArrayFamily TypedArrayInstances TypedArrayChecks

abbrev lexAll := AccessorScan.lexAll

inductive ErrorName where
  | typeError | rangeError
  deriving Repr, DecidableEq, Lean.ToExpr

structure Throwing where
  kind : Element
  getter : Getter
  expected : ErrorName
  deriving Repr, Lean.ToExpr

inductive Program where
  | typeOf (kind : Element) (expected : Values.Text) (thenProbe : Option Throwing)
  | throws (probe : Throwing)
  | construct (kind : Element) (expected : Bool)
  | fields (target : Target) (expected : BuiltinProbe.Expectation)
  | prototype (kind newTarget : Element) (expected : BuiltinProbe.Expectation)
  deriving Repr, Lean.ToExpr

def requires : Program → Option String
  | .fields .. | .prototype .. => some "propertyHelper.js"
  | .construct .. => some "isConstructor.js"
  | _ => none

def proto (kind : Element) : Target := ⟨kind,.constructor,.named "prototype"⟩

namespace Parser
open TypedArrayConstructors (concrete)

def fromRoot (r : Root) (key : Member) : Option Target := do
  return ⟨← concrete r.name,TypedArrayInheritance.Parser.side r,key⟩

def readGetter : Member → Option Getter
  | .named "buffer" => some .buffer
  | .named "byteLength" => some .byteLength
  | .named "length" => some .length
  | .named "byteOffset" => some .byteOffset
  | .tag => some .tag
  | _ => none

def throwing : Tokens → Option Throwing
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: rest => do
    let (r,.semi :: .rc :: xs) ← TypedArrayBrands.Parser.reference rest | none
    guard r.base.prototype
    let [] ← AccessorScripts.Parser.endAssertion xs | none
    let expected ← match error with
      | "TypeError" => some ErrorName.typeError
      | "RangeError" => some ErrorName.rangeError
      | _ => none
    return ⟨← concrete r.base.name,← readGetter (← r.member),expected⟩
  | _ => none

def creation : Reader Element
  | .word "new" :: .word name :: .lp :: .rp :: rest
  | .word "new" :: .word name :: .lp :: .decimal 0 :: .rp :: rest => do
    return (← concrete name,rest)
  | _ => none

def propertyValue : TypedArrayProperties.Operand → Option V
  | .literal s => do return .primitive (← s.eval)
  | .read r => do
    guard r.member.isNone
    return .object (address (TypedArrayInheritance.Parser.side r.base) (← concrete r.base.name))
  | _ => none

def descriptor (ts : Tokens) : Option (Target × BuiltinProbe.Expectation) := do
  let .data a c ← TypedArrayProperties.Parser.request ts | none
  guard a.target.member.isNone
  let site ← fromRoot a.target.base a.key
  let expected ← match c.value with
    | none => some none
    | some operand => (propertyValue operand).map some
  return (site,.data expected c.writable c.enumerable c.configurable)

def probe (site : Target) (yes no : String) : Reader Bool
  | .word name :: rest => do
    guard (name = yes ∨ name = no)
    let (a,tail) ← TypedArrayProperties.Parser.address rest
    guard a.target.member.isNone
    guard ((← fromRoot a.target.base a.key) = site)
    match tail with
    | [.rp] => return (decide (name = yes),[])
    | .rp :: .semi :: xs => return (decide (name = yes),xs)
    | _ => none
  | _ => none

def tested (r : Root) (key : Member) (ts : Tokens) : Option Program := do
  let site ← fromRoot r key
  let (operand,tail) ← TypedArrayProperties.Parser.operand ts
  let value ← propertyValue operand
  let (e,tail) ← probe site "verifyEnumerable" "verifyNotEnumerable"
    (← AccessorScripts.Parser.endAssertion tail)
  let (w,tail) ← probe site "verifyWritable" "verifyNotWritable" tail
  let (c,[]) ← probe site "verifyConfigurable" "verifyNotConfigurable" tail | none
  return .fields site (.data (some value) w e c)

def compared (r : Root) : Tokens → Option Program
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: rest => do
    guard r.prototype
    let kind ← concrete r.name
    let (newTarget,.rp :: xs) ← creation rest | none
    let (target,claim) ← descriptor (← AccessorScripts.Parser.endAssertion xs)
    guard (target = proto kind)
    return .prototype kind newTarget claim
  | _ => none

def asserted : Tokens → Option Program
  | .word "typeof" :: .word name :: .comma :: .text expected :: xs => do
    let kind ← concrete name
    let rest ← AccessorScripts.Parser.endAssertion xs
    if rest.isEmpty then return .typeOf kind expected none
    return .typeOf kind expected (some (← throwing rest))
  | .word "isConstructor" :: .lp :: .word name :: .rp :: .comma :: .word answer :: xs => do
    guard (answer = "true" ∨ answer = "false")
    let kind ← concrete name
    let (other,[.semi]) ← creation (← AccessorScripts.Parser.endAssertion xs) | none
    guard (other = kind)
    return .construct kind (decide (answer = "true"))
  | ts => do
    let (r,.comma :: rest) ← TypedArrayBrands.Parser.reference ts | none
    match r.member with
    | some key => tested r.base key rest
    | none => compared r.base rest

def program (ts : Tokens) : Option Program := do
  if let some body := TypedArrayInheritance.Parser.start ts then return ← asserted body
  if let some p := throwing ts then return .throws p
  let (target,expected) ← descriptor ts
  return .fields target expected

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayConcrete
