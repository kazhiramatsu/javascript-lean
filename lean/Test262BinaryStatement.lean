import Test262BinaryExpr

/-!
Read the whole assertion or throw statement, including messages. A
successful 'if (p) throw ...; else { if (q) throw ...; }' has exactly
the same two tests, in order, as the two consecutive guards. There are
no declarations or other statements in those arms. The same reduction
holds when the else arm is a single braced, rejecting if. A following
else would bind to the inner if, outside this restricted syntax.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

namespace Read
open ProtoRealm.Read (take)

def fault : Reader Fault
  | ⟨.word "TypeError",_⟩ :: tail => some (.typeError,tail)
  | ⟨.word "RangeError",_⟩ :: tail => some (.rangeError,tail)
  | ⟨.word "ReferenceError",_⟩ :: tail => some (.referenceError,tail)
  | _ => none

def failMessage (s : Bool) : Reader Expr
  | ⟨.word "throw",_⟩ :: ⟨.word "new",false⟩ :: ⟨.word "Test262Error",_⟩ :: ⟨.lp,_⟩ :: t => do
    let (msg,t) ← expr s 2 t
    let rest ← take [.rp,.semi] t
    return (msg,rest)
  | _ => none

def rejection (s : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  let t ← take [.word "if",.lp] ts
  let (p,t) ← expr s 1 t
  let (msg,t) ← failMessage s (← take [.rp,.lc] t)
  return (.rejectIf p msg,← take [.rc] t)

def conditional (s : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let (first,tail) ← rejection s ts
  if let some t := take [.word "else",.lc] tail then
    let (second,t) ← rejection s t
    return ([first,second],← take [.rc] t)
  if let some t := take [.word "else"] tail then
    let (second,t) ← rejection s t
    if let ⟨.word "else",_⟩ :: _ := t then none
    else some ([first,second],t)
  else some ([first],tail)

def endAssertion : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => take [.rp,.semi] rest
  | ts => take [.rp,.semi] ts

def callback (s : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let inner ← ((do
    let ⟨.word name,_⟩ :: tail := ts | none
    guard (FunctionText.recognizes name)
    take [.lp,.rp,.lc] tail) <|> do
    let ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: t := ts | none
    return t)
  let start ← match inner with
    | ⟨.word "return",_⟩ :: t :: tail => if t.line then none else some (t :: tail)
    | _ => some inner
  guard (statementStart start)
  let (v,t) ← expr s 1 start
  let tail ← take [.semi,.rc] t <|> take [.rc] t
  return (v,tail)

def assertion (s : Bool) : Reader Statement
  | ⟨.word "assert",_⟩ :: ⟨.lp,_⟩ :: t => do
    let (arg,t) ← expr s 2 t
    return (.check arg,← endAssertion t)
  | ⟨.word "assert",_⟩ :: ⟨.dot,_⟩ :: ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: t => do
    if method = "throws" then
      if let some (e,t) := fault t then
        let (body,t) ← callback s (← take [.comma] t)
        return (.raises e body,← endAssertion t)
      let ⟨.word name,_⟩ :: t := t | none
      guard (Realm.scriptIdentifier name)
      let (body,t) ← callback s (← take [.comma] t)
      return (.raisesUser name body,← endAssertion t)
    guard (method == "sameValue" || method == "notSameValue")
    let (a,t) ← expr s 2 t
    let (b,t) ← expr s 2 (← take [.comma] t)
    return (.same (method == "sameValue") a b,← endAssertion t)
  | _ => none

end Read

end JsProof.Test262.BinaryScript
