import Test262FunctionNewRead

/-!
The property helper is confined to a separate grammar and authenticated mode. The final token check also rejects any extra statements or assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken numberToken booleanToken)

namespace Read

def accessors (obj : String) (k : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "getFunc",.eq,.word "function",.lp,.rp,.lc,.word "return"] ts
  let ts ← take [.number 100,.semi,.rc,.semi,.word "var",.word "data",.eq,lit "data",.semi] (← tight ts)
  let ts ← take [.word "var",.word "setFunc",.eq,.word "function",.lp,.word "value",.rp,.lc,
    .word "data",.eq,.word "value",.semi,.rc,.semi] ts
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.word obj,.dot,.word "prototype",
    .comma,lit k,.comma,.lc,.word "get",.colon,.word "getFunc",.comma,.word "set",.colon,
    .word "setFunc",.comma,.word "configurable",.colon,.word "true",.rc,.rp,.semi] ts
  empty .expression "fun" ts

def verify (base : L) (k : String) : Reader Request := fun ts => do
  let ts ← take ([.word "verifyProperty",.lp] ++ base ++ [.comma,lit k,.comma,.lc]) ts
  let (w,ts) ← booleanToken (← take [.word "writable",.colon] ts)
  let (e,ts) ← booleanToken (← take [.comma,.word "enumerable",.colon] ts)
  let (c,ts) ← booleanToken (← take [.comma,.word "configurable",.colon] ts)
  pure (⟨w,e,c⟩,← take [.comma,.rc,.rp,.semi] ts)

def sameText (arg : L) (suffix : L) : Reader Values.Text := fun ts => do
  let (s,ts) ← textToken (← take ([.word "assert",.dot,.word "sameValue",.lp] ++ arg ++ [.comma]) ts)
  pure (s,← take (suffix ++ [.rp,.semi]) ts)

def ctor : Reader Program := fun ts => do
  let ts ← take [.word "var",.word "desc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "Object",.dot,.word "prototype",.comma,lit "constructor",.rp,.semi] ts
  let ts ← accessors "Object" "constructor" ts
  let base := dot "fun" "prototype"
  let (v,ts) ← sameText (.word "typeof" :: base ++ [.dot,.word "constructor"]) [] ts
  let (d,ts) ← verify base "constructor" ts
  let (s,ts) ← sameText [.word "data"] [.comma,lit "data"] ts
  pure (.constructor v d s,ts)

def proto : Reader Program := fun ts => do
  let ts ← accessors "Function" "prototype" (← take [.word "try",.lc] ts)
  let base := dot "fun" "prototype"
  let (n,ts) ← numberToken (← take ([.word "assert",.dot,.word "notSameValue",.lp] ++ base ++ [.comma]) ts)
  let (v,ts) ← sameText (base ++ [.dot,.word "toString",.lp,.rp]) [] (← take [.rp,.semi] ts)
  let (d,ts) ← verify [.word "fun"] "prototype" ts
  let (s,ts) ← sameText [.word "data"] [] ts
  let ts ← take [.rc,.word "finally",.lc,.word "delete",.word "Function",.dot,.word "prototype",
    .dot,.word "prototype",.semi,.rc] ts
  pure (.prototype n v d s,ts)

def grammar : Mode → Reader Program
  | .plain => plain
  | .properties => fun ts => ctor ts <|> proto ts

end Read

def read (m : Mode) (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.grammar m ts | none
  if p.mode = m then some p else none

theorem exact_source {m ts p} : read m ts = some p ↔
    Read.grammar m ts = some (p,[]) ∧ p.mode = m := by
  constructor
  · intro ok
    obtain ⟨⟨q,t⟩,parsed,ok⟩ := GeneratorMeta.unpack ok
    cases t with
    | cons _ _ => cases ok
    | nil =>
      change (if q.mode = m then some q else none) = some p at ok
      split at ok
      · cases ok; exact ⟨parsed,by assumption⟩
      · cases ok
  · rintro ⟨parsed,mode⟩
    refine GeneratorMeta.repack parsed ?_
    change (if p.mode = m then some p else none) = some p
    rw [ite_eq_left mode]

end JsProof.Test262.FunctionNew
