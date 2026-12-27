import Test262PromiseMethodCallbacks

/-! A complete read of a Script with explicit semicolons. The declaration
    order bounds all free names, including references in delayed callbacks.
    A global reserved before a then call may hold the resulting promise by
    the time a callback reads it, including the self-resolution case. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod

def readHead (s : Scope) : Reader Head
  | ⟨.word "Promise",_⟩ :: ⟨.dot,_⟩ :: ⟨.word op,_⟩ :: ⟨.lp,_⟩ :: ts => do
    guard (op == "resolve" || op == "reject")
    let (x,rest) ← argument s ts
    return (.immediate (op == "reject") x,rest)
  | ⟨.word "new",_⟩ :: ⟨.word "Promise",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (code,tail) ← executor s ts
    return (.construct code,← take [.rp] tail)
  | ⟨.lp,_⟩ :: ⟨.word "new",_⟩ :: ⟨.word "Promise",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (code,tail) ← executor s ts
    return (.construct code,← take [.rp,.rp] tail)
  | ⟨.word name,_⟩ :: t@⟨.dot,_⟩ :: ts => do
    guard (s.free name)
    return (.existing name,t :: ts)
  | _ => none

def readChain (s : Scope) (save : Option String) (ts : Tokens) : Option (Statement × Tokens) := do
  let (head,tail) ← readHead s ts
  let (steps,rest) ← links s (tail.length+1) tail
  return (.chain head steps save,rest)

def getter (s : Scope) (ts : Tokens) : Option (Expr × Tokens) := do
  let ⟨.str key,_⟩ :: tail ← take [.comma] ts | none
  guard (key == [116,104,101,110])
  let tail ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.word "throw"] tail
  guard (sameLine tail)
  let (x,rest) ← expr s tail
  return (x,← take [.semi,.rc,.rc,.rp] rest)

def poison (s : Scope) (name : String) (ts : Tokens) : Option (Statement × Tokens) := do
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc] ts
  let (x,rest) ← getter s ts
  return (.poison name x,rest)

def wrapper (s : Scope) (name : String) (ts : Tokens) : Option (Statement × Tokens) := do
  let (x,tail) ← pushValue s (← take [.word "function",.lp,.rp,.lc] ts)
  let rest ← take [.word "return"] tail
  guard (sameLine rest)
  let rest ← take [.word "Promise",.dot,.word "prototype",.dot,.word "then",.dot,.word "apply",
    .lp,.word "this",.comma,.word "arguments",.rp,.semi,.rc,.semi] rest
  return (.wrapper name x,rest)

def initializer (s : Scope) (name : String) (ts : Tokens) : Option (Statement × Tokens) := do
  if let some pair := poison s name ts then return pair
  if let some (fn@⟨.word "function",_⟩ :: tail) := take [.lc,.word "then",.colon] ts then
    let (code,tail) ← executor s (fn :: tail)
    return (.thenable name code,← take [.rc] tail)
  if let some pair := readChain s (some name) ts then return pair
  let (x,rest) ← expr s ts
  return (.init name x,rest)

def declarator (s : Scope) : Reader (Scope × List Statement)
  | ⟨.word "sequence",_⟩ :: ⟨.eq,_⟩ :: ⟨.lb,_⟩ :: ⟨.rb,_⟩ :: ts => do
    guard (!s.sequence)
    return (({ s with sequence := true },[.array]),ts)
  | ts => do
    let (name,tail) ← variableId ts
    guard (!s.globals.contains name)
    let t := { s with globals := name :: s.globals }
    let some rest := take [.eq] tail | return ((t,[.reserve name]),tail)
    let (op,more) ← initializer t name rest
    return ((t,[.reserve name,op]),more)

def declarations : Nat → Scope → Reader (Scope × List Statement)
  | 0,_,_ => none
  | n+1,s,ts => do
    let ((t,ops),tail) ← declarator s ts
    if let some more := take [.comma] tail then
      let ((u,rest),last) ← declarations n t more
      return ((u,ops ++ rest),last)
    return ((t,ops),← take [.semi] tail)

def statement (s : Scope) : Reader Statement
  | ts@(⟨.word "assert",_⟩ :: _) | ts@(⟨.word "checkSequence",_⟩ :: _) => do
    let (test,tail) ← checkTest s ts
    return (.test test,tail)
  | ⟨.word "Object",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "defineProperty",_⟩ :: ⟨.lp,_⟩ ::
      ⟨.word name,_⟩ :: ts => do
    guard (s.free name)
    let (x,rest) ← getter s ts
    return (.accessor name x,← take [.semi] rest)
  | ⟨.word name,_⟩ :: ⟨.dot,_⟩ :: ⟨.word "then",_⟩ :: ⟨.eq,_⟩ :: ts => do
    guard (s.free name)
    if let some pair := wrapper s name ts then return pair
    let (code,tail) ← executor s ts
    return (.overrideThen name code,← take [.semi] tail)
  | ⟨.word name,_⟩ :: ⟨.eq,_⟩ :: ts => do
    guard (s.free name)
    let (op,tail) ← initializer s name ts
    return (op,← take [.semi] tail)
  | ⟨.word name,_⟩ :: ⟨.lp,_⟩ :: ts => do
    guard (s.free name)
    let (x,rest) ← argument s ts
    return (.invoke name x,← take [.semi] rest)
  | ts => do
    if let some (x,rest) := pushValue s ts then return (.push x,rest)
    let (op,tail) ← readChain s none ts
    return (op,← take [.semi] tail)

def statements : Nat → Scope → Tokens → Option (List Statement)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,s,⟨.word "var",_⟩ :: ts => do
    let ((t,ops),rest) ← declarations (ts.length+1) s ts
    return ops ++ (← statements n t rest)
  | n+1,s,ts => do
    let (op,rest) ← statement s ts
    return op :: (← statements n s rest)

def parse (ts : Tokens) : Option Program :=
  (statements (ts.length+1) {} ts).map Program.mk

end JsProof.Test262.PromiseMethod
