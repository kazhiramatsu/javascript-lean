import Test262BindingTests

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
Scripts with binding declarations, catch parameters or loop bindings.
A throws assertion controls the phase of execution that it encloses.
The tests after a block are evaluated with the outer environment.
-/
namespace Read

def endTests (ts : Tokens) : Option (List Test) := do
  let (xs,[]) ← tests (ts.length + 1) ts | none
  return xs

def finish (expected : Option Error) (ts : Tokens) : Option (List Test) := do
  let ts ← if expected.isSome then errorEnd ts else some ts
  endTests ts

def outer (ts : Tokens) : Option Error × Tokens :=
  match errorStart ts with
  | some (e,rest) => (some e,rest)
  | none => (none,ts)

def declarationKind : Reader Bool
  | ⟨.word "let",_⟩ :: tail | ⟨.word "const",_⟩ :: tail => some (true,tail)
  | ⟨.word "var",_⟩ :: tail => some (false,tail)
  | _ => none

def declaration (setup : List Setup) (e : Option Error) (ts : Tokens) : Option Program := do
  let (lexical,ts) ← declarationKind ts
  let ((pat,names),⟨.eq,_⟩ :: more) ← pattern ts | none
  let (arg,⟨.semi,_⟩ :: tail) ← expr more | none
  let (body,tail) ← tests (tail.length+1) tail
  let after ← finish e tail
  guard (e.isSome || after.isEmpty)
  return {
    setup, site := .declaration lexical, pattern := pat, names, argument := arg,
    body, resume := false, expected := e, after}

def handler (setup : List Setup) (e : Option Error) (ts : Tokens) : Option Program := do
  let ts ← returnedThrow ts
  let (arg,rest) ← expr ts
  let ts ← take [.semi,.rc,.word "catch",.lp] rest
  let ((pat,names),⟨.rp,_⟩ :: rest) ← pattern ts | none
  let (body,tail) ← block rest
  let after ← finish e tail
  return {
    setup, site := .handler, pattern := pat, names, argument := arg,
    body, resume := false, expected := e, after}
where
  returnedThrow : Tokens → Option Tokens
    | ⟨.lc,_⟩ :: ⟨.word "throw",_⟩ :: t@⟨_,false⟩ :: ts => some (t :: ts)
    | _ => none

def loopBody (expected : Option Error) (ts : Tokens) : Option (List Test × Tokens) := do
  if expected.isSome then
    return ([],← take [.lc,.word "return",.semi,.rc] ts)
  block ts

def head (lexical : Bool) : Reader (Site × Expr)
  | ⟨.word "of",_⟩ :: ts => do
    let (arg,⟨.rp,_⟩ :: tail) ← expr ts | none
    return ((.forOf lexical,arg),tail)
  | ⟨.eq,_⟩ :: ts => do
    let (arg,⟨.semi,_⟩ :: more) ← expr ts | none
    if let some tail := take [.semi,.rp] more then
      return ((.loop lexical none,arg),tail)
    let (x,ts) ← variableId more
    let ts ← take [.word "<", .number 1, .semi, .rp] ts
    return ((.loop lexical (some x),arg),ts)
  | _ => none

def iteration (setup : List Setup) (e : Option Error) (ts : Tokens) : Option Program := do
  let ⟨.lp,_⟩ :: more := ts | none
  let (lexical,ts) ← declarationKind more
  let ((pat,names),rest) ← pattern ts
  let ((site,arg),rest) ← head lexical rest
  let (body,tail) ← loopBody e rest
  let after ← finish e tail
  return {
    setup, site, pattern := pat, names, argument := arg, body, resume := false,
    expected := e, after}

def direct (setup : List Setup) (ts : Tokens) : Option Program :=
  match outer ts with
  | (e,⟨.word "try",_⟩ :: tail) => handler setup e tail
  | (e,⟨.word "for",_⟩ :: tail) => iteration setup e tail
  | (e,tail) => declaration setup e tail

end Read

end JsProof.Test262.Destructuring
