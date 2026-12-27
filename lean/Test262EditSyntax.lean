import Test262EditRealm
import Test262EditLex

/-! Direct and borrowed array methods. The old Test262 idiom which
throws a diagnostic upon strict inequality is parsed as a complete
conditional statement. Even the unreachable diagnostic operand must
have valid syntax. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.EditScripts
open Objects ArrayUpdate

abbrev lexAll := ArrayScan.lexAll
abbrev Input := SearchEffects.Input
abbrev Property := SearchScripts.Property
abbrev Fault := SearchEffects.Fault

def localName (id : String) : Bool :=
  CallbackScripts.variableName id || ["arrObj","newArrObj","pop","push","shift","unshift","original","copy","actual"].contains id

structure Call where
  method : Method
  holder : Input
  explicit : Option Input
  args : List Input
  deriving Repr, Lean.ToExpr

inductive Expr where
  | input (v : Input)
  | typeName (v : Input)
  | invoke (call : Call)
  | own (id : String) (key : Key)
  | absent (id : String) (key : Key)
  | tag (id : String)
  | brand (id : String)
  | concat (x y z : Values.Text)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | setup (s : CallbackScripts.Statement)
  | borrow (id : String) (method : Method)
  | borrowObject (method : Method)
  | remove (id : String) (property : Property)
  | fixed (k : Key) (v : SearchEffects.Term)
  | installTag (id : String)
  | restrictObject (id : String) (freeze : Bool)
  | lock (id : String)
  | bind (fresh : Bool) (id : String) (expr : Expr)
  | skip (c : Call)
  | same (negate : Bool) (left right : Expr)
  | strict (left right : Expr) (message : Values.Text) (diagnostic : Option Expr)
  | truth (expr : Expr)
  | throws (fault : Fault) (c : Call)
  deriving Repr, Lean.ToExpr

namespace Parser

abbrev Reader := CallbackScripts.Parser.Reader
abbrev Tokens := CallbackScripts.Parser.Tokens

def method : String → Option Method
  | "slice" => some (.cut .slice)
  | "splice" => some (.cut .splice)
  | "push" => some (.ends .push)
  | "pop" => some (.ends .pop)
  | "shift" => some (.ends .shift)
  | "unshift" => some (.ends .unshift)
  | _ => none

def input : Reader Input
  | .word id :: xs => do
    if localName id then
      if let some (k,tail) := CallbackScripts.Parser.property xs then
        return (.basic (.read (.name id) k),tail)
      return (.basic (.basic (.name id)),xs)
    SearchEffects.Parser.input (.word id :: xs)
  | xs => SearchEffects.Parser.input xs

private def suffixCall (holder : Input) (m : Method) : Reader Call
  | .lp :: xs => do
    let (items,rest) ← SearchScripts.Parser.args input xs.length xs
    return (⟨m,holder,none,items⟩,rest)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: items,rest) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨m,holder,some receiver,items⟩,rest)
  | _ => none

def expr : Reader Expr
  | .word "typeof" :: xs => do
    let (v,tail) ← input xs
    return (.typeName v,tail)
  | .text a :: .sign false :: .text b :: .sign false :: .text c :: xs => some (.concat a b c,xs)
  | .bang :: .word id :: .dot :: .word "hasOwnProperty" :: .lp :: xs => do
    guard (localName id)
    if let .word _ :: _ := xs then return ← none
    let (k,.rp :: tail) ← SearchScripts.Parser.key xs | none
    return (.absent id k,tail)
  | .word id :: .dot :: .word "hasOwnProperty" :: .lp :: xs => do
    guard (localName id)
    if let .word _ :: _ := xs then return ← none
    let (k,.rp :: tail) ← SearchScripts.Parser.key xs | none
    return (.own id k,tail)
  | .word id :: .dot :: .word "getClass" :: .lp :: .rp :: xs => do
    guard (localName id)
    return (.tag id,xs)
  | .word "Array" :: .dot :: .word "isArray" :: .lp :: .word id :: .rp :: xs => do
    guard (localName id)
    return (.brand id,xs)
  | xs => do
    let (v,tail) ← input xs
    match tail with
    | .dot :: .word id :: rest => do
      let (call,ending) ← suffixCall v (← method id) rest
      return (.invoke call,ending)
    | _ => return (.input v,tail)

end Parser
end JsProof.Test262.EditScripts
