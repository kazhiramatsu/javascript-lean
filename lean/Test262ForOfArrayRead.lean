import Test262ForOfArrayWalk

/-!
A comma between elements can represent an elision. A comma after
an element and immediately before ] adds no slot. The getter variant
requires an exact descriptor, throw, catch assertion and counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sparse
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)

inductive Program where
  | iterate (xs : Slots) (method : Method) (count : Nat)
  | throwing (count : Nat)
  deriving Lean.ToExpr

def atom : Reader Atom
  | ⟨.word "NaN",_⟩ :: ts => some (.primitive (.number .nan),ts)
  | ts => do
    let (v,ts) ← Completions.literal ts
    pure (.primitive v.datum,ts)

def slots : Nat → Reader Slots
  | 0,_ => none
  | n+1,ts => do
    if let some tail := take [.rb] ts then pure ([],tail)
    else if let some tail := take [.comma] ts then
      let (xs,ts) ← slots n tail
      pure (none::xs,ts)
    else
      let (v,ts) ← atom ts
      if let some tail := take [.comma] ts then
        let (xs,ts) ← slots n tail
        pure (some v::xs,ts)
      else pure ([some v],← take [.rb] ts)

def counter (name msg : String) (ts : Tokens) : Option Nat := do
  let ts ← take (Completions.same ++ [.word name,.comma]) ts
  let (n,ts) ← smallNumber ts
  let [] ← take [.comma,.str (ascii msg),.rp,.semi] ts | none
  pure n

def danger (ts : Tokens) : Option Program := do
  let ts ← initializeVar "iterationCount" (.number 0) ts
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "array",.comma,
    .str (ascii "0"),.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.word "throw"] ts
  let ts ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.rp,.semi]
    (← tight ts)
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc] ts
  let ts ← head "value" "array" ts
  let ts ← addOne "iterationCount" ts
  let ts ← take [.rc,.rc,.rp,.semi] ts
  pure (.throwing (← counter "iterationCount" "The loop body is not evaluated" ts))

def method : Reader Method
  | ⟨.lb,_⟩ :: ts => do
    let ts ← take [.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp] ts
    pure (.iterator,ts)
  | ⟨.dot,_⟩ :: ts => do
    if let some rest := take [.word "keys",.lp,.rp] ts then pure (.keys,rest)
    else pure (.entries,← take [.word "entries",.lp,.rp] ts)
  | ts => some (.direct,ts)

def indexed : List Lexeme := [.word "array",.lb,.word "i",.rb]

def compareFields (field rhs : List Lexeme) (suffix : Option String := none) : List Lexeme :=
  let endMsg := match suffix with
    | none => []
    | some s => [Lexeme.plus,.str (ascii (": value (array " ++ s ++ ")"))]
  Completions.same ++ [.word "value"] ++ field ++ [.comma] ++ rhs ++
    [.comma,.str (ascii "element at index "),.plus,.word "i"] ++ endMsg ++ [.rp,.semi]

def assertions : Method → List Lexeme
  | .entries =>
    compareFields [.lb,.number 0,.rb] [.word "i"] (some "key") ++
    compareFields [.lb,.number 1,.rb] indexed (some "value") ++
    compareFields [.dot,.word "length"] [.number 2] (some "length")
  | .keys => compareFields [] [.word "i"]
  | .direct | .iterator => compareFields [] indexed

def read (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "array",.eq,.lb] ts
  let (xs,ts) ← slots 33 ts
  let ts ← semi ts
  if xs.isEmpty then danger ts
  else
    let ts ← initializeVar "i" (.number 0) ts
    let ts ← take [.word "for",.lp,.word "var",.word "value",.word "of",.word "array"] ts
    let (m,ts) ← method ts
    let ts ← take ([.rp,.lc] ++ assertions m) ts
    let ts ← increment "i" ts
    let n ← counter "i" "Visits all elements" (← take [.rc] ts)
    pure (.iterate xs m n)

end JsProof.Test262.ForOf.Sparse
