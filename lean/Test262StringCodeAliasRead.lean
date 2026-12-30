import Test262StringCodeAliasCall

/-! All occurrences of the static name, stored alias, own key and
catch binding must agree. No other global or ambient call is admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.StringCodeAlias
open TypedArrayBrands (Reader Tokens)
open StringCodes (Method)

abbrev lexAll := RegExpScan.lexAll

def safe (id : String) :=
  Realm.scriptIdentifier id && !["arguments","eval","String","Symbol","Test262Error"].contains id

def staticName : Reader Method
  | .word "String"::.dot::.word id::ts => do return (← StringCodes.method id,ts)
  | _ => none

def own (m : Method) : Tokens → Option Tokens
  | .word "String"::.dot::.word "hasOwnProperty"::.lp::.text key::.rp::t =>
    if key = Assignments.ascii m.name then some t else none
  | _ => none

def failure : Tokens → Option Tokens
  | .rp::.lc::.word "throw"::.word "new"::.word "Test262Error"::.lp::.text _::.sign false::t =>
    some t
  | _ => none

def typeGuard : Reader (Method × Values.Text)
  | .word "if"::.lp::.word "typeof"::t => do
    let (m,.word "!=="::.text tag::t) ← staticName t | none
    let .word "typeof"::t ← failure t | none
    let (n,.rp::.semi::.rc::t) ← staticName t | none
    guard (m = n)
    return ((m,tag),t)
  | _ => none

def ownership (m : Method) : Tokens → Option Tokens
  | .word "if"::.lp::.bang::.lp::t => do
    let .rp::t ← own m t | none
    let .rp::.semi::.rc::t ← own m (← failure t) | none
    return t
  | _ => none

def traits (ts : Tokens) : Option Program := do
  let ((m,tag),t) ← typeGuard ts
  let .word "if"::.lp::t ← ownership m t | none
  let (n,.dot::.word "length"::.word "!=="::.decimal arity::t) ← staticName t | none
  let (q,[.dot,.word "length",.rp,.semi,.rc]) ← staticName (← failure t) | none
  guard (m = n ∧ m = q ∧ arity ≤ 9007199254740991)
  return .metadata m tag arity

def arguments (alias : String) : Reader (List StringCalls.Input)
  | .word id::.lp::ts => if id = alias then StringCodes.params {} 32 ts else none
  | _ => none

def action (m : Method) (alias : String) : Tokens → Option Program
  | .word "if"::.lp::t => do
    let (args,.word "!=="::.text want::t) ← arguments alias t | none
    let (_,[.rp,.semi,.rc]) ← arguments alias (← failure t) | none
    return .call m alias args want
  | .word "try"::.lc::.word "var"::.word dest::.gt::.word "new"::ts => do
    let (args,[.semi,.word "throw",.word "new",.word "Test262Error",.lp,.text _,.rp,.semi,.rc,
      .word "catch",.lp,.word caught,.rp,.lc,.word "if",.lp,.word used,.word "instanceof",
      .word "Test262Error",.rp,.word "throw",.word repeated,.semi,.rc]) ← arguments alias ts | none
    guard (safe dest && safe caught && alias != dest && alias != caught && dest != caught &&
      caught == used && caught == repeated)
    return .construct m alias args .rethrowHarness
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringCodes.restricted ts)
  let t := ts.map Lex.Token.kind
  if let .word "var"::.word alias::.gt::t := t then
    guard (safe alias)
    let (m,.semi::.word "delete"::t) ← staticName t | none
    let (n,.semi::t) ← staticName t | none
    guard (m = n)
    return ← action m alias t
  traits t

end JsProof.Test262.StringCodeAlias
