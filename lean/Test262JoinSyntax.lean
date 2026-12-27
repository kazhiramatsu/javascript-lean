import Test262JoinRealm

/-! A closed Script grammar. Method lookup uses the written holder and
an explicit .call receiver remains a distinct expression. Only local
variable names and intrinsic paths in the admitted realm can resolve. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.JoinScripts
open Objects

abbrev lexAll := ArrayLines.lexAll
abbrev Term := SearchEffects.Term
abbrev Property := SearchScripts.Property
abbrev Program := SearchEffects.Program
abbrev Fault := SearchEffects.Fault

def localName (s : String) : Bool := ConcatScripts.localName s || s == "object"

inductive Input where
  | basic (v : ConcatScripts.Input)
  | routine (body : Program)
  | member (getter : Bool) (body : Program)
  deriving Lean.ToExpr

structure Call where
  method : Method
  holder : Input
  explicit : Option Input
  args : List Input
  deriving Lean.ToExpr

inductive Expr where
  | input (v : Input)
  | invoke (c : Call)
  | prototype (m : Method)
  deriving Lean.ToExpr

inductive Statement where
  | bind (fresh : Bool) (id : String) (value : Expr)
  | write (base : Term) (property : Property) (value : Input)
  | borrow (base : Term) (m : Method)
  | remove (base : Term) (property : Property)
  | accessor (base : Term) (k : Key) (body : Program) (config : Option Bool)
  | skip (call : Call)
  | strict (a b : Expr)
  | same (neg : Bool) (a b : Expr)
  | throws (expected : Fault) (call : Call)
  deriving Lean.ToExpr

namespace Parser
abbrev Reader := SearchEffects.Parser.Reader
abbrev Tokens := SearchEffects.Parser.Tokens

def method : String → Option Method
  | "join" => some .join
  | "toString" => some .stringify
  | _ => none

def property : Reader Property
  | .dot :: .word "join" :: rest => some (.key ArrayJoin.joinKey,rest)
  | .lb :: .text [106,111,105,110] :: .rb :: rest => some (.key ArrayJoin.joinKey,rest)
  | xs => CallbackScripts.Parser.property xs

def key : Reader Key
  | .text [106,111,105,110] :: rest => some (ArrayJoin.joinKey,rest)
  | .word _ :: _ => none
  | xs => SearchScripts.Parser.key xs

private def hook : Reader ConcatScripts.Member
  | .word id :: .colon :: .word "null" :: rest => do
    return ((← SearchEffects.Parser.hookName id,none),rest)
  | .word id :: .lp :: .rp :: .lc :: xs
  | .word id :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let kind ← SearchEffects.Parser.hookName id
    let (body,rest) ← SearchEffects.Parser.program xs
    return ((kind,some body),rest)
  | _ => none

private def hookInput (xs : Tokens) : Option (Input × Tokens) := do
  let (first,tail) ← hook xs
  match tail with
  | .rc :: rest | .comma :: .rc :: rest =>
    return (.basic (.methods [first]),rest)
  | .comma :: more =>
    let (second,.rc :: rest) ← hook more | none
    guard (first.1 ≠ second.1)
    return (.basic (.methods [first,second]),rest)
  | _ => none

private def joinMember : Reader Input
  | .word "get" :: .word "join" :: .lp :: .rp :: .lc :: xs => do
    let (body,.rc :: rest) ← SearchEffects.Parser.program xs | none
    return (.member true body,rest)
  | .word "join" :: .lp :: .rp :: .lc :: xs
  | .word "join" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (body,.rc :: rest) ← SearchEffects.Parser.program xs | none
    return (.member false body,rest)
  | .word "join" :: .colon :: xs => do
    let (v,.rc :: rest) ← ConcatScripts.Parser.term xs | none
    return (.basic (.record [(ArrayJoin.joinKey,.term v)]),rest)
  | _ => none

def input (xs : Tokens) : Option (Input × Tokens) := do
  match xs with
  | .lc :: tail =>
    if let some entry := joinMember tail then return entry
    if let some methods := hookInput tail then return methods
  | .word "object" :: tail =>
    return (.basic (.shared (.item (.term (.name "object")))),tail)
  | .word "new" :: .word "Array" :: .lp :: .word "object" :: .rp :: tail
  | .word "Array" :: .lp :: .word "object" :: .rp :: tail =>
    return (.basic (.shared (.construct [.term (.name "object")])),tail)
  | .word "function" :: _ =>
    let (program,rest) ← SearchEffects.Parser.function xs
    return (.routine program,rest)
  | _ => pure ()
  let (v,tail) ← ConcatScripts.Parser.input xs
  return (.basic v,tail)

private def suffixCall (holder : Input) (m : Method) : Reader Call
  | .lp :: xs => do
    let (args,after) ← SearchScripts.Parser.args input xs.length xs
    return (⟨m,holder,none,args⟩,after)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: args,after) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨m,holder,some receiver,args⟩,after)
  | _ => none

def expr : Reader Expr
  | .word "Array" :: .dot :: .word "prototype" :: .dot :: .word name :: .dot ::
      .word "prototype" :: tail => do
    return (.prototype (← method name),tail)
  | xs => do
    let (holder,tail) ← input xs
    if let .dot :: .word id :: rest := tail then
      let (c,after) ← suffixCall holder (← method id) rest
      return (.invoke c,after)
    return (.input holder,tail)

end Parser
end JsProof.Test262.JoinScripts
