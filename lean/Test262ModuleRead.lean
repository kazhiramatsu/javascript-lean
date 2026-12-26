import Test262ModuleSyntax

/-! Complete module items for the import, export and top-level await
fragment. Nothing discards the body after an import. In particular a
link failure cannot be obtained from a malformed entry point. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules
open JsProof.Test262.Runtime

namespace Parse

def constructor : Reader Error
  | ⟨.word "new", _⟩ :: ⟨.word x, _⟩ :: ⟨.lp, _⟩ :: ts => do
    let e ← errorName x
    let ⟨.rp, _⟩ :: rest := (match ts with | ⟨.str _, _⟩ :: more => more | _ => ts) | none
    return (e, rest)
  | _ => none

def rejection : Reader Error
  | ⟨.word "Promise", _⟩ :: ⟨.dot, _⟩ :: ⟨.word "reject", _⟩ :: ⟨.lp, _⟩ :: ts => do
    let (e, ⟨.rp, _⟩ :: rest) ← constructor ts | none
    return (e, rest)
  | _ => none

private def awaitThen : Reader Action
  | ⟨.word "Promise", _⟩ :: ⟨.dot, _⟩ :: ⟨.word "resolve", _⟩ ::
      ⟨.lp, _⟩ :: ⟨.rp, _⟩ :: ⟨.dot, _⟩ :: ⟨.word "then", _⟩ :: ⟨.lp, _⟩ ::
      ⟨.lp, _⟩ :: ⟨.rp, _⟩ :: ⟨.arrow, false⟩ :: ⟨.lc, _⟩ :: ⟨.word "return", _⟩ ::
      t@⟨.word "Promise", false⟩ :: ts => do
    let (e, ⟨.semi, _⟩ :: ⟨.rc, _⟩ :: ⟨.rp, _⟩ :: ⟨.semi, _⟩ :: rest) ← rejection (t :: ts) | none
    return (.awaitReaction e, rest)
  | _ => none

def awaited : Reader Action
  | ⟨.word "import", _⟩ :: ⟨.lp, _⟩ :: ⟨.str units, _⟩ :: ⟨.rp, _⟩ :: ⟨.semi, _⟩ :: ts => do
    let name ← ascii units
    guard (fileFormat name = some .javascript)
    return (.awaitImport { name }, ts)
  | ⟨.number _, _⟩ :: ⟨.semi, _⟩ :: ts => some (.awaitValue, ts)
  | ⟨.word x, _⟩ :: ⟨.semi, _⟩ :: ts => do
    guard (fresh x)
    return (.awaitLocal x, ts)
  | ts => do
    match rejection ts with
    | some (e, ⟨.semi, _⟩ :: rest) => return (.awaitFailure e, rest)
    | _ => awaitThen ts

private def invoked : Reader Action
  | ⟨.lp, _⟩ :: ⟨.word "function", _⟩ :: ⟨.lp, _⟩ :: ⟨.rp, _⟩ :: ⟨.lc, _⟩ :: ts => do
    let (e, ⟨.rc, _⟩ :: ⟨.rp, _⟩ :: ⟨.lp, _⟩ :: ⟨.rp, _⟩ :: ⟨.semi, _⟩ :: rest) ←
      Runtime.Parse.exception false ts | none
    return (.raise e, rest)
  | _ => none

def expression : Reader Action
  | ⟨.word "await", _⟩ :: ts => awaited ts
  | ⟨.word x, _⟩ :: ⟨.semi, _⟩ :: rest => do
    guard (fresh x)
    return (.read x, rest)
  | ⟨.str _, _⟩ :: ⟨.semi, _⟩ :: rest
  | ⟨.number _, _⟩ :: ⟨.semi, _⟩ :: rest
  | ⟨.tenths _ _, _⟩ :: ⟨.semi, _⟩ :: rest => some (.pure, rest)
  | ts => invoked ts

def declaration : Reader (String × Action)
  | ⟨.word "var", _⟩ :: ⟨.word name, _⟩ :: ⟨.semi, _⟩ :: rest => do
    guard (identifier name)
    return ((name, .pure), rest)
  | ⟨.word "var", _⟩ :: ⟨.word name, _⟩ :: ⟨.eq, _⟩ :: ts => do
    guard (fresh name)
    let (e, ⟨.semi, _⟩ :: rest) ← rejection ts | none
    return ((name, .rejected name e), rest)
  | ⟨.word "const", _⟩ :: ⟨.word name, _⟩ :: ⟨.eq, _⟩ :: ts => do
    guard (identifier name)
    let (a, rest) ← expression ts
    return ((name, a), rest)
  | _ => none

def exports : Reader (List Item)
  | ⟨.star, _⟩ :: ts => do
    let (r, rest) ← fromRequest false ts
    return ([.star r], rest)
  | ⟨.lc, _⟩ :: ⟨.rc, _⟩ :: ts => do
    let (r, rest) ← fromRequest false ts
    return ([.request r .effect], rest)
  | ⟨.lc, _⟩ :: ts => do
    let ((x, alias), tail) ← singleName ts
    match tail with
    | ⟨.semi, _⟩ :: rest =>
      guard (identifier x)
      return ([.publish alias x], rest)
    | _ =>
      let (r, rest) ← fromRequest false tail
      return ([.forward alias r x], rest)
  | ⟨.word "default", _⟩ :: ts => do
    let (a, rest) ← expression ts
    return ([.declaration "*default*" a, .publish "default" "*default*"], rest)
  | ts => do
    let ((x, a), rest) ← declaration ts
    return ([.declaration x a, .publish x x], rest)

private def assertion : Reader (List Item)
  | ⟨.dot, _⟩ :: ⟨.word "sameValue", _⟩ :: ⟨.lp, _⟩ :: ⟨.word x, _⟩ :: ts => do
    guard (identifier x)
    let more := match ts with
      | ⟨.dot, _⟩ :: ⟨.word _, _⟩ :: rest => rest
      | _ => ts
    match more with
    | ⟨.comma, _⟩ :: ⟨.number _, _⟩ :: ⟨.rp, _⟩ :: ⟨.semi, _⟩ :: rest
    | ⟨.comma, _⟩ :: ⟨.tenths _ _, _⟩ :: ⟨.rp, _⟩ :: ⟨.semi, _⟩ :: rest =>
      return ([.effect .unsupported], rest)
    | _ => none
  | _ => none

def item : Reader (List Item)
  | ⟨.semi, _⟩ :: rest => some ([], rest)
  | ⟨.word "import", _⟩ :: ts => imports ts
  | ⟨.word "export", _⟩ :: ts => exports ts
  | ⟨.word "$DONOTEVALUATE", _⟩ :: ⟨.lp, _⟩ :: ⟨.rp, _⟩ :: ⟨.semi, _⟩ :: rest =>
    some ([.effect .unsupported], rest)
  | ⟨.word "assert", _⟩ :: ts => assertion ts
  | ⟨.word "throw", _⟩ :: ⟨.str _, false⟩ :: ⟨.semi, _⟩ :: rest
  | ⟨.word "throw", _⟩ :: ⟨.word "new", false⟩ :: ⟨.word "Error", _⟩ ::
    ⟨.lp, _⟩ :: ⟨.rp, _⟩ :: ⟨.semi, _⟩ :: rest => some ([.effect .unsupported], rest)
  | t@⟨.word "throw", _⟩ :: ts => do
    let (e, rest) ← Runtime.Parse.exception false (t :: ts)
    return ([.effect (.raise e)], rest)
  | ⟨.word "await", _⟩ :: ts => do
    let (a, rest) ← awaited ts
    return ([.effect a], rest)
  | ts => do
    let ((x, a), rest) ← declaration ts
    return ([.declaration x a], rest)

def items : Nat → Tokens → Option (List Item)
  | 0, _ => none
  | _+1, [] => some []
  | fuel+1, ts => do
    let (head, rest) ← item ts
    return head ++ (← items fuel rest)

end Parse

def userBinding (name : String) : Bool :=
  !(["assert", "$DONOTEVALUATE", "globalThis", "Promise", "Error"].contains name) &&
    (errorName name).isNone

def parse (ts : Tokens) : Option Record := do
  let body ← Parse.items (ts.length + 1) ts
  let m := record body
  guard (admissible m)
  guard ((m.locals ++ m.imported).all userBinding)
  return m

end JsProof.Test262.Modules
