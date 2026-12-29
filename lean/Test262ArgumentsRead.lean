import Test262ArgumentsSyntax

/-! Parse the complete call and the caller. A guarded assertion is
accepted inside a catch only when the protected prefix has an explicit
Test262Error sentinel and the handler checks for exactly a TypeError.
Checks do not use the catch binding except for that guard. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ArgumentScripts
open DescriptorScripts
open DescriptorScripts.Parser

namespace Read

-- A closing call followed on a new line by a verifyProperty call
-- cannot continue as a single expression.
def tokens : Lex.Tokens → Tokens
  | ⟨.rp,_,_⟩ :: ⟨.word "verifyProperty",_,true⟩ :: xs =>
    .rp :: .semi :: .word "verifyProperty" :: tokens xs
  | x :: xs => x.kind :: tokens xs
  | [] => []

private def checkParam : Reader Statement
  | .word "if" :: .lp :: .word id :: .bang :: .gt :: .gt :: xs => do
    guard (localName id)
    let (v,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .sign false :: .word again :: .rp :: .semi :: .rc :: rest) ←
      SearchScripts.Parser.scalar xs | none
    guard (again == id)
    return (.check (.equal false (.name id) (.scalar v)),rest)
  | _ => none

private def typeCheck (name : String) : Reader Unit
  | .word "if" :: .lp :: .bang :: .lp :: .word e :: .word "instanceof" ::
    .word "TypeError" :: .rp :: .rp :: .lc :: .word "throw" :: .word "new" ::
    .word "Test262Error" :: .lp :: .text _ :: .sign false :: .word again ::
    .rp :: .semi :: .rc :: tail => do
    guard (e == name && again == name)
    return ((),tail)
  | _ => none

private def mentions (name : String) : Lex.Kind → Bool
  | .word id => id == name
  | _ => false

private def handler (name : String) : Nat → Bool → Reader (List Statement)
  | _, true, .rc :: rest => some ([],rest)
  | 0, _, _ => none
  | n+1, seen, xs => do
    if let some (_,rest) := typeCheck name xs then
      guard (!seen)
      handler name n true rest
    else
      let (s,rest) ← checkParam xs <|> statement xs
      guard (show Bool from match s with | .probe .. | .check .. | .same .. => true | _ => false)
      guard (!(xs.take (xs.length-rest.length)).any (mentions name))
      let (tail,more) ← handler name n seen rest
      return (s::tail,more)

private def guarded (xs : Tokens) : Option (List Statement × Tokens) := do
  let (a,.semi :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .text _ :: .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word name :: .rp ::
    .lc :: body) ← action xs | none
  guard (localName name)
  let (checks,rest) ← handler name body.length false body
  return (.caught true a :: checks,rest)

private def block : Nat → Reader (List Statement × List Statement)
  | _, .rc :: rest => some (([],[]),rest)
  | 0, _ => none
  | n+1, .word "try" :: .lc :: xs => do
    let (group,rest) ← guarded xs
    let ((hoist,body),tail) ← block n rest
    return ((hoist,group ++ body),tail)
  | n+1, xs => do
    if let some (d,rest) := declaration xs then
      let ((hoist,body),tail) ← block n rest
      return ((d::hoist,body),tail)
    let (s,rest) ← checkParam xs <|> statement xs
    let ((hoist,body),tail) ← block n rest
    return ((hoist,s::body),tail)

-- A leading lexical declaration is initialized with a primitive before
-- any statement can observe it. A colliding var or function declaration
-- would be an early error.
private def functionCode (params : List String) (xs : Tokens) :
    Option (List Statement × Tokens) := do
  match xs with
  | .word "let" :: .word id :: .gt :: vs => do
    guard (localName id && !params.contains id)
    let (v,.semi :: more) ← SearchScripts.Parser.scalar vs | none
    let ((hoist,body),rest) ← block more.length more
    guard (!(hoist ++ body).any (fun s => match s with
      | .declare x _ => id == x
      | _ => false))
    return (hoist ++ (.declare id (some (.scalar v)) :: body),rest)
  | _ => do
    let ((hoist,body),rest) ← block xs.length xs
    return (hoist ++ body,rest)

def call (name : Option String) (xs : Tokens) : Option Program := do
  let (params,.lc :: inside) ← formals xs.length xs | none
  let (body,caller) ← functionCode params inside
  let (args,rest) ← match name with
    | none => invocationTail caller
    | some fn => do
      let .word id :: .lp :: vs := caller | none
      guard (id == fn && localName fn && !params.contains fn)
      actualList vs.length vs
  guard (show Bool from match rest with | [] | [.semi] => true | _ => false)
  return ⟨params,args,body⟩

-- In an assert(f(...)) caller, the returned value must be exactly
-- true. At the very end of the function, "if (p) return true" returns
-- undefined on the untaken branch. Only the taken branch can pass.
private def returning : Nat → Reader (List Statement)
  | 0,_ => none
  | _+1,.word "return" :: ts => do
    let (value,.semi :: .rc :: rest) ← expr ts | none
    return ([.check value],rest)
  | _+1,.word "if" :: .lp :: ts => do
    let (value,.rp :: .word "return" :: .word "true" :: .semi :: .rc :: rest) ← expr ts | none
    return ([.check (.negative (.negative value))],rest)
  | n+1,ts => do
    let (s,tail) ← statement ts
    let (body,rest) ← returning n tail
    return (s::body,rest)

def asserted (fn : String) (xs : Tokens) : Option Program := do
  let (params,.lc :: inside) ← formals xs.length xs | none
  guard (localName fn && !params.contains fn)
  let (body,tail) ← returning inside.length inside
  let tail := match tail with
    | .semi :: rest => rest
    | _ => tail
  let .word "assert" :: .lp :: .word f :: .lp :: vs := tail | none
  guard (f == fn)
  let (args,rest) ← actualList vs.length vs
  let rest := match rest with
    | .comma :: .text _ :: more => more
    | _ => rest
  guard (show Bool from match rest with
    | [.rp] | [.rp,.semi] => true
    | _ => false)
  return ⟨params,args,body⟩

end Read

def parseProgram (ts : Lex.Tokens) : Option Program := do
  guard (contiguous ts)
  match Read.tokens ts with
  | .semi :: .lp :: .word "function" :: .lp :: xs
  | .lp :: .word "function" :: .lp :: xs => Read.call none xs
  | .word "function" :: .word fn :: .lp :: xs => Read.call (some fn) xs <|> Read.asserted fn xs
  | _ => none

end JsProof.Test262.ArgumentScripts
