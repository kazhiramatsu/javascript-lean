import Test262RangeCompare

/-! A closed array-operations fragment. The argument list is evaluated
before conversion. Lexical names have no implicit global fallback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.RangeScripts
open Objects ArrayRange

abbrev lexAll := ArrayScan.lexAll
abbrev Input := SearchEffects.Input
abbrev Term := SearchEffects.Term
abbrev Property := SearchScripts.Property
abbrev Fault := SearchEffects.Fault

def localName (s : String) : Bool :=
  EditScripts.localName s ||
  ["reverse","array2","start","end","startIndex","index","order","spliced","valueOfCallCount",
    "result2","reversed","zero","zeroReversed","oneReversed","s","p"].contains s

structure Call where
  method : Method
  holder : Input
  explicit : Option Input
  args : List Input
  deriving Lean.ToExpr

inductive Expr where
  | input (v : Input)
  | invoke (c : Call)
  | instanceOf (c : Call) (kind : CallbackScripts.Instance)
  | typeMethod (m : Method)
  | own (neg : Bool) (id : String) (key : Key)
  | member (id : String) (k : Key)
  | defined (v : Input) (k : Key) (getter : SearchEffects.Program) (config : Option Bool)
  | frozen (v : Input)
  | arrayBrand (id : String)
  deriving Lean.ToExpr

inductive Binding where
  | declare | lexical | update
  deriving DecidableEq, Lean.ToExpr

inductive Statement where
  | setup (s : CallbackScripts.Statement)
  | write (base : Term) (key : Property) (value : Input)
  | borrow (id : String) (method : Method)
  | borrowObject (method : Method)
  | install (v : Input) (k : Key) (getter : SearchEffects.Program) (config : Option Bool)
  | remove (base : Term) (key : Property)
  | bind (kind : Binding) (id : String) (value : Expr)
  | skip (c : Call)
  | same (negate : Bool) (left right : Expr)
  | strict (left right : Expr)
  | matches (actual expected : Expr)
  | truth (expr : Expr)
  | throws (fault : Fault) (c : Call)
  deriving Lean.ToExpr

namespace Parser
abbrev Reader := CallbackScripts.Parser.Reader
abbrev Tokens := CallbackScripts.Parser.Tokens

def method : String → Option Method
  | "at" => some .atIndex
  | "copyWithin" => some .copyWithin
  | "fill" => some .fill
  | "reverse" => some .reverse
  | "toReversed" => some .toReversed
  | "toSpliced" => some .toSpliced
  | "with" => some .withIndex
  | _ => none

def term : Reader Term
  | .word id :: xs => if localName id then some (.name id,xs)
    else SearchEffects.Parser.term (.word id :: xs)
  | xs => SearchEffects.Parser.term xs

def input : Reader Input
  | .word "Symbol" :: .lp :: .decimal n :: .rp :: xs => do
    guard (n ≤ ArraySearch.limit)
    let .string label := Assign.indexKey n | none
    return (.basic (.basic (.symbol (some label))),xs)
  | .word id :: xs => do
    if localName id then
      if let some (k,tail) := CallbackScripts.Parser.property xs then
        return (.basic (.read (.name id) k),tail)
      return (.basic (.basic (.name id)),xs)
    SearchEffects.Parser.input (.word id :: xs)
  | xs => SearchEffects.Parser.input xs

private def suffixCall (holder : Input) (m : Method) : Reader Call
  | .lp :: xs => do
    let (args,rest) ← SearchScripts.Parser.args input xs.length xs
    return (⟨m,holder,none,args⟩,rest)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: args,rest) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨m,holder,some receiver,args⟩,rest)
  | _ => none

private def own (neg : Bool) (id : String) (xs : Tokens) : Option (Expr × Tokens) := do
  guard (localName id)
  if let .word _ :: _ := xs then return ← none
  let (k,.rp :: tail) ← SearchScripts.Parser.key xs | none
  return (.own neg id k,tail)

private def instanceKind : String → Option CallbackScripts.Instance
  | "Array" => some .array
  | "Object" => some .object
  | "Boolean" => some .boolean
  | "String" => some .string
  | "Number" => some .number
  | _ => none

private def getter : Reader SearchEffects.Program
  | .word "get" :: .lp :: .rp :: .lc :: xs => SearchEffects.Parser.program xs
  | .word "get" :: .colon :: xs => SearchEffects.Parser.function xs
  | _ => none

private def flags : Reader (Option Bool)
  | .rc :: .rp :: tail | .comma :: .rc :: .rp :: tail => some (none,tail)
  | .comma :: .word "configurable" :: .colon :: .word b :: .rc :: .rp :: tail
  | .comma :: .word "configurable" :: .colon :: .word b :: .comma :: .rc :: .rp :: tail => do
    guard (b == "true" || b == "false")
    return (some (b == "true"),tail)
  | _ => none

def definition : Reader Expr
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => do
    let (base,.comma :: rest) ← input xs | none
    if let .word _ :: _ := rest then return ← none
    let (k,.comma :: .lc :: tail) ← SearchScripts.Parser.key rest | none
    let (program,more) ← getter tail
    let (config,ending) ← flags more
    return (.defined base k program config,ending)
  | _ => none

def expr : Reader Expr
  | .lp :: .decimal n :: .word "in" :: .word id :: .rp :: xs => do
    guard (n ≤ 2^53 && localName id)
    return (.member id (Assign.indexKey n),xs)
  | .word "Object" :: .dot :: .word "defineProperty" :: xs =>
    definition (.word "Object" :: .dot :: .word "defineProperty" :: xs)
  | .word "typeof" :: .word "Array" :: .dot :: .word "prototype" :: .dot :: .word m :: xs =>
    do return (.typeMethod (← method m),xs)
  | .word "Object" :: .dot :: .word "freeze" :: .lp :: xs => do
    let (v,.rp :: tail) ← input xs | none
    return (.frozen v,tail)
  | .word id :: .dot :: .word "hasOwnProperty" :: .lp :: xs => own false id xs
  | .bang :: .word id :: .dot :: .word "hasOwnProperty" :: .lp :: xs => own true id xs
  | .word "Array" :: .dot :: .word "isArray" :: .lp :: .word id :: .rp :: xs => do
    guard (localName id)
    return (.arrayBrand id,xs)
  | xs => do
    let (v,tail) ← input xs
    match tail with
    | .dot :: .word id :: rest => do
      let (call,ending) ← suffixCall v (← method id) rest
      if let .word "instanceof" :: .word ctor :: more := ending then
        return (.instanceOf call (← instanceKind ctor),more)
      return (.invoke call,ending)
    | _ => return (.input v,tail)

end Parser
end JsProof.Test262.RangeScripts
