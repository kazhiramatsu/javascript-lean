import Test262ClassReturnRead

/-!
One source unit includes every preparation, both base and derived bodies,
a single construction request or an inspection-only block, and the actual
SameValue and throws assertions in order. The iterator profiles read the
complete @@iterator, next and return method bodies.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

namespace Reader

def close (ts : Tokens) : Option (Close × Tokens) := do
  if let some tail := eat (.word "throw") ts then
    let (x,tail) ← localId (← inlineToken tail)
    return (.raise x,← eat .semi tail)
  let (method,tail) ← localId (← take [.word "this",.dot] ts)
  let tail ← take [.lp,.rp,.semi,.word "return"] tail
  return (.invoke method,← take [.lc,.word "done",.colon,.word "true",.rc,.semi] (← inlineToken tail))

def iterator (ts : Tokens) : Option (Init × Tokens) := do
  let rest ← take [.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,
    .word "return"] ts
  let rest ← take [.word "this",.semi,.rc,.comma,.word "next",.lp,.rp,.lc,.word "return"]
    (← inlineToken rest)
  let rest ← take [.lc,.word "done",.colon,.word "false",.rc,.semi,.rc,.comma,
    .word "return",.lp,.rp,.lc] (← inlineToken rest)
  let (closing,rest) ← close rest
  return (.iterator closing,← take [.rc,.comma,.rc,.semi] rest)

def initial (ts : Tokens) : Option (Init × Tokens) := do
  if let some tail := eat .semi ts then return (.uninitialized,tail)
  let rest ← eat .eq ts
  if let some tail := take [.number 0,.semi] rest then return (.counter,tail)
  if let some tail := take [.word "new",.word "Test262Error",.lp,.rp,.semi] rest then
    return (.error,tail)
  iterator rest

def globals : Nat → Parse (List Global)
  | 0,_ => none
  | n+1,⟨.word "var",line⟩::ts => do
    let some (x,rest) := localId ts | return ([],⟨.word "var",line⟩::ts)
    let (init,rest) ← initial rest
    let (later,tail) ← globals n rest
    guard (!(later.any (fun v => v.name == x)))
    return (⟨x,init⟩::later,tail)
  | _,ts => some ([],ts)

def namedParent (ts : Tokens) : Option (Parent × Tokens) := do
  let (x,rest) ← classId (← eat (.word "class") ts)
  let rest ← take [.lc,.word "constructor",.lp,.rp,.lc] rest
  let (writes,rest) ← if let some tail := take [.word "this",.dot,.word "prop",.eq] rest then do
    let (n,tail) ← nat tail
    pure (some n,← eat .semi tail)
  else some (none,rest)
  let count := increment rest
  let tail ← take [.rc,.rc] ((count.map Prod.snd).getD rest)
  return (⟨some x,writes,count.map Prod.fst⟩,tail)

def header (ts : Tokens) : Option ((String × Bool) × Tokens) := do
  if let some tail := eat (.word "var") ts then
    let (name,tail) ← classId tail
    return ((name,true),← take [.eq,.word "class",.word "extends"] tail)
  let (name,tail) ← classId (← eat (.word "class") ts)
  return ((name,false),← eat (.word "extends") tail)

def heritage (parent : Option Parent) (x : String) (ts : Tokens) :
    Option (Option Parent × Tokens) := do
  if let some base := parent then
    let some name := base.name | none
    guard (x != name)
    return (some base,← eat (.word name) ts)
  if let some rest := eat (.word "null") ts then return (none,rest)
  return (some {name := none},← take [.word "class",.lc,.rc] ts)

def definition (ts : Tokens) : Option (Definition × Tokens) := do
  let base := namedParent ts
  let ((x,expr),rest) ← header ((base.map Prod.snd).getD ts)
  let (parent,rest) ← heritage (base.map Prod.fst) x rest
  let rest ← eat .lc rest
  let (field,rest) ← if let some tail := take [.word "field",.eq,.increment] rest then do
    let (name,tail) ← localId tail
    pure (some name,← eat .semi tail)
  else some (none,rest)
  let ctor := constructor rest
  guard (ctor.isSome || (parent.isNone && field.isNone))
  let tail ← eat .rc ((ctor.map Prod.snd).getD rest)
  let tail ← if expr then eat .semi tail else some tail
  return (⟨x,expr,parent,field,ctor.map Prod.fst⟩,tail)

def callNew (ts : Tokens) : Option (String × Tokens) := do
  let (x,tail) ← classId (← eat (.word "new") ts)
  return (x,← take [.lp,.rp,.semi] tail)

def start (name : String) (ts : Tokens) : Option (Start × Tokens) := do
  if let some tail := take [.word "assert",.dot,.word "throws",.lp] ts then
    let (error,rest) ← expected tail
    let (x,rest) ← callNew (← take [.comma,.word "function",.lp,.rp,.lc] rest)
    return (.expect error x,← message (← eat .rc rest))
  if let some tail := eat (.word "var") ts then
    let (dest,rest) ← localId tail
    let (x,tail) ← callNew (← eat .eq rest)
    guard (x == name)
    return (.assign dest,tail)
  if let some (x,tail) := callNew ts then
    guard (x == name)
    return (.discard,tail)
  return (.skip,ts)

def keys : Nat → Parse (List String)
  | 0,_ => none
  | n+1,⟨.dot,_⟩::ts => do
    let (x,rest) ← word ts
    guard (x == "prototype" || x == "constructor" || x == "prop" || x == "field")
    let (restKeys,tail) ← keys n rest
    return (x::restKeys,tail)
  | _,ts => some ([],ts)

def path (ts : Tokens) : Option (Path × Tokens) := do
  let (name,rest) ← word ts
  guard (lower name || upper name || name == "Object" || name == "Function")
  let (trail,tail) ← keys 4 rest
  return (⟨name,trail⟩,tail)

def operand (ts : Tokens) : Option (Operand × Tokens) := do
  if let some (v,rest) := literal ts then return (.literal v,rest)
  if let some rest := eat (.word "typeof") ts then
    let (p,tail) ← path rest
    return (.typeOf p,tail)
  if let some rest := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    let (p,tail) ← path rest
    return (.prototypeOf p,← eat .rp tail)
  let (p,tail) ← path ts
  if let some rest := eat (.word "instanceof") tail then
    guard p.keys.isEmpty
    let (target,rest) ← classId rest
    return (.instanceOf p.root target,rest)
  return (.path p,tail)

def assertions : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,rest) ← operand (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
    let (b,rest) ← operand (← eat .comma rest)
    return ⟨a,b⟩::(← assertions n (← message rest))

end Reader

def parse (ts : Tokens) : Option Program := do
  let (globals,rest) ← Reader.globals 10 ts
  let (d,rest) ← Reader.definition rest
  let (start,rest) ← Reader.start d.name rest
  let claims ← Reader.assertions 24 rest
  let p := Program.mk globals d start claims
  guard p.valid
  return p
end JsProof.Test262.Classes.Derived
