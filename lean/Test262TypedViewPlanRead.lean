import Test262TypedViewPlan

/-! Shared reader for resizable view declarations. The immutable
references for the four constructor forms are resolved by name, while
their byte offsets and optional fixed lengths come from the arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.TypedViewPlan.Read
open IteratorResize (Site)
open IteratorResize.Read (name width loop)
open KeyedTable.Read (Reader take word)

def beginLoop (ts : Lex.Tokens) : Option Lex.Tokens := do
  let t ← take [.word "CreateResizableArrayBuffer",.lp] (← take loop ts)
  let (4,t) ← width t | none
  let (8,t) ← width (← take [.comma] t) | none
  take [.rp,.semi] t

def site : Reader Site := fun ts => do
  if let some parsed := IteratorResize.Read.site ts then return parsed
  let (x,t) ← name (← take [.word "const"] ts)
  return (⟨x,⟨0,none⟩⟩,← take [.eq,.word "new",.word "ctor",.lp,.word "rab",.rp,.semi] t)

def sites : Nat → Reader Layout
  | 0,t => some ([],t)
  | n+1,t => do
    if let some (x,ts) := site t then
      let (xs,rest) ← sites n ts
      return (x :: xs,rest)
    return ([],t)

def layout (ts : Lex.Tokens) : Option (Layout × Lex.Tokens) := do
  let (xs,t) ← sites 4 (← beginLoop ts)
  guard (!xs.isEmpty && valid xs)
  return (xs,t)

def resize : Reader Nat := fun t => do
  let (n,t) ← width (← take [.word "rab",.dot,.word "resize",.lp] t)
  return (n,← take [.rp,.semi] t)

def sameLine (ts : Lex.Tokens) : Option Unit := guard (ts.head?.any fun t => !t.line)

def arrow (ts : Lex.Tokens) : Option Lex.Tokens := do
  let t ← take [.lp,.rp] ts
  sameLine t
  take [.arrow,.lc] t

def throwing : Reader Bool := fun t => do
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  guard (x == "TypeError" || x == "RangeError")
  return (x == "TypeError",← arrow (← take [.comma] t))

def closeThrow (ts : Lex.Tokens) := take [.rc,.rp,.semi] ts

end JsProof.Test262.TypedViewPlan.Read
