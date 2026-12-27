import Test262ObjectLiteralTerms

/-!
Assert.throws is limited to a free shorthand reference in an isolated
callback. Dead diagnostic branches of old-style Test262 checks are
parsed, including concatenations, not elided by text search.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

namespace Read

def close (ts : Tokens) : Option Tokens := do
  if let ⟨.comma,_⟩::⟨.str _,_⟩::tail := ts then return ← take [.rp,.semi] tail
  take [.rp,.semi] ts

def own (ts : Tokens) : Option (Statement × Tokens) := do
  if let some rest := take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
      .dot,.word "call",.lp] ts then
    let (x,tail) ← name rest
    let (k,tail) ← text (← take [.comma] tail)
    return (.own false x k,← close (← take [.rp] tail))
  let (x,ts) ← name ts
  let (k,tail) ← text (← take [.dot,.word "hasOwnProperty",.lp] ts)
  return (.own true x k,← close (← take [.rp] tail))

def assertion (ts : Tokens) : Option (Statement × Tokens) := do
  let ts ← take [.word "assert"] ts
  if let some tail := take [.dot,.word "sameValue",.lp] ts then
    let (a,tail) ← term tail
    let (b,tail) ← term (← take [.comma] tail)
    return (.same a b,← close tail)
  let ts ← take [.lp] ts
  if let some result := own ts then return result
  let (a,tail) ← term ts
  let (b,tail) ← term (← take [.different] tail)
  return (.different a b,← close tail)

def legacy (ts : Tokens) : Option (Statement × Tokens) := do
  let (a,ts) ← term (← take [.word "if",.lp] ts)
  let (b,ts) ← term (← take [.different] ts)
  let ⟨.word "new",false⟩::ts ← take [.rp,.lc,.word "throw"] ts | none
  let (_,ts) ← text (← take [.word "Test262Error",.lp] ts)
  if let some tail := take [.plus,.lp] ts then
    let (_,tail) ← term tail
    return (.guardEq a b,← take [.rp,.rp,.semi,.rc] tail)
  return (.guardEq a b,← take [.rp,.semi,.rc] ts)

def verify (ts : Tokens) : Option (Statement × Tokens) := do
  let (x,ts) ← name (← take [.word "verifyProperty",.lp] ts)
  let (k,ts) ← text (← take [.comma] ts)
  let ts ← take [.comma,.lc] ts
  let data : Option (Datum × Tokens) := do
    let (value,tail) ← primitive (← take [.word "value",.colon] ts)
    return (value,← take [.comma,.word "writable",.colon,.word "true",.comma] tail)
  let expected := ((data.map Prod.fst).map Expected.data).getD .accessor
  let tail ← take [.word "enumerable",.colon,.word "true",.comma,.word "configurable",
    .colon,.word "true"] ((data.map Prod.snd).getD ts)
  let tail := (take [.comma] tail).getD tail
  return (.verify x k expected,← take [.rc,.rp,.semi] tail)

def statement (ts : Tokens) : Option (Statement × Tokens) := do
  match ts with
  | ⟨.word "var",_⟩::_ => declaration ts
  | ⟨.word "void",_⟩::tail =>
    let (items,rest) ← literal tail
    return (.discard items,← take [.semi] rest)
  | ⟨.word "eval",_⟩::_ =>
    let (code,rest) ← evaluation ts
    return (.evaluate code,← take [.semi] rest)
  | ⟨.word "if",_⟩::_ => legacy ts
  | ⟨.word "assert",_⟩::_ => assertion ts
  | ⟨.word "verifyProperty",_⟩::_ => verify ts
  | _ => assign ts

def statements : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (s,rest) ← statement ts
    return s :: (← statements n rest)

def missing (ts : Tokens) : Option Program := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let dest : Option (String × Tokens) := do
    let (x,ts) ← name (← take [.word "var"] ts)
    return (x,← take [.eq] ts)
  let ts ← if let some (_,tail) := dest then some tail else take [.lp] ts
  let (x,ts) ← name (← take [.lc] ts)
  let ts ← take [.rc] ts
  let ts ← if dest.isSome then some ts else take [.rp] ts
  let [] ← close (← take [.semi,.rc] ts) | none
  guard (Realm.scriptIdentifier x && dest.map Prod.fst != some x)
  return .missing (dest.map Prod.fst) x

end Read

def includesLiteral : Statement → Bool
  | .declare _ (some (.literal _)) | .declare _ (some (.evalText _))
  | .assign .. | .evaluate .. | .discard .. => true
  | _ => false

def parse (ts : Tokens) : Option Program := do
  if let some p := Read.missing ts then return p
  let steps ← Read.statements 48 ts
  guard (steps.any includesLiteral)
  return .statements steps
end JsProof.Test262.ObjectLiteral
