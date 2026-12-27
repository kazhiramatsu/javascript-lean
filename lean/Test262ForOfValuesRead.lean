import Test262ForOfValuesProgram

/-!
Read the exact calls, head bindings and comparisons. Include
all next-method operations, the initialization inside each outer
iteration and the ordered string-variable shifts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sequence
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight textToken)

def number (ts : Tokens) : Option (Scalar × Tokens) := do
  let (n,ts) ← smallNumber ts
  pure (.num n,ts)

def numbers : Nat → Reader (List Scalar)
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← number ts
    if let some tail := take [.comma] ts then
      let (xs,ts) ← numbers n tail
      pure (v::xs,ts)
    else pure ([v],← take [.rb] ts)

def ordinaryChecks (p : Producer) (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "expected",.eq,.lb] ts
  let (want,ts) ← numbers 32 ts
  let ts ← initializeVar "i" (.number 0) (← semi ts)
  let ts ← head "x" "iterable" ts
  let ts ← take (Completions.same ++ [.word "x",.comma,.word "expected",.lb,
    .word "i",.rb,.rp,.semi]) ts
  let (n,[]) ← assertion "i" (← take [.rc] (← increment "i" ts)) | none
  guard (n ≤ 32)
  pure (.flat p want n)

def customRead (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "iterable",.eq,.lc,.rc,.semi,.word "iterable",
    .lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,.word "function",.lp,.rp,.lc] ts
  let ts ← initializeVar "j" (.number 0) ts
  let ts ← tight (← take [.word "return"] ts)
  let ts ← take [.lc,.word "next",.colon,.word "function",.lp,.rp,.lc,
    .word "j",.eq,.word "j",.plus] ts
  let (delta,ts) ← smallNumber ts
  let ts ← tight (← take [.semi,.word "return"] ts)
  let ts ← take [.lc,.word "value",.colon,.word "j",.comma,.word "done",.colon,.word "j",.same] ts
  let (limit,ts) ← smallNumber ts
  let ts ← take [.rc,.semi,.rc,.rc,.rc,.semi] ts
  ordinaryChecks (.custom delta limit) ts

def rhs (x : String) (ts : Tokens) : Option (Scalar × Tokens) := do
  let (v,ts) ← number (← take [.word x,.eq] ts)
  pure (v,← semi ts)

def startLevel (target expected counter parameter : String) (ts : Tokens) :
    Option (Scalar × Scalar × Tokens) := do
  let ts ← take [.word target,.eq,.word "values",.lp,.rp,.semi] ts
  let (a,ts) ← rhs expected ts
  let ts ← take [.word counter,.eq,.number 0,.semi] ts
  let ts ← head parameter target ts
  let ts ← take (Completions.same ++ [.word parameter,.comma,.word expected,.rp,.semi]) ts
  let (b,ts) ← rhs expected ts
  pure (a,b,← increment counter ts)

def generatedRead (ts : Tokens) : Option Program := do
  let (p,ts) ← values ts
  guard (p.poison.isNone && !p.cleanup && p.values.length ≤ 32)
  if let some more := take [.word "var",.word "iterable",.eq,.word "values",.lp,.rp,.semi] ts then
    ordinaryChecks (.generate p.values) more
  else
    let ts ← take [.word "var",.word "outerIterable",.comma,.word "expectedOuter",.comma,
      .word "i",.comma,.word "innerIterable",.comma,.word "expectedInner",.comma,.word "j",.semi] ts
    let (a,b,ts) ← startLevel "outerIterable" "expectedOuter" "i" "x" ts
    let (x,y,ts) ← startLevel "innerIterable" "expectedInner" "j" "y" ts
    let (m,ts) ← assertion "j" (← take [.rc] ts)
    let (n,[]) ← assertion "i" (← take [.rc] ts) | none
    pure (.nested p.values ⟨a,b,n⟩ ⟨x,y,m⟩)

def names := ["first","second","third","fourth","fifth","sixth","seventh","eighth"]

def textVar (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (s,ts) ← textToken (← take [.word "var",.word name,.eq] ts)
  pure (s,← semi ts)

def queue : List String → Reader (List Scalar)
  | [],ts => some ([],ts)
  | name::more,ts =>
    match textVar name ts with
    | none => some ([],ts)
    | some (s,tail) => do
      let (xs,tail) ← queue more tail
      pure (.text s::xs,tail)

def shift : List String → Tokens → Option Tokens
  | [],_ => none
  | [x],ts => take [.word x,.eq,.word "null",.semi] ts
  | x::y::xs,ts => do
    let ts ← take [.word x,.eq,.word y,.semi] ts
    shift (y::xs) ts

def textRead (ts : Tokens) : Option Program := do
  let (s,ts) ← textVar "string" ts
  let (xs,ts) ← queue names ts
  let ts ← initializeVar "iterationCount" (.number 0) ts
  let ts ← head "value" "string" ts
  let ts ← take (Completions.same ++ [.word "value",.comma,.word "first",.rp,.semi]) ts
  let ts ← shift (names.take xs.length) ts
  let ts ← addOne "iterationCount" ts
  let (n,[]) ← assertion "iterationCount" (← take [.rc] ts) | none
  pure (.flat (.string s) xs n)

def bounded : Program → Bool
  | .flat (.custom _ limit) _ _ => decide (limit ≤ 2^53)
  | _ => true

def read (ts : Tokens) : Option Program := do
  let p ← generatedRead ts <|> customRead ts <|> textRead ts
  if bounded p then some p else none

theorem read_bounded {ts p} (h : read ts = some p) : bounded p = true := by
  rw [read] at h
  obtain ⟨q,_,h⟩ := GeneratorMeta.unpack h
  split at h
  · rename_i yes
    cases h
    exact yes
  · cases h

def profile : Profile Program Report := ⟨read,evaluate,accept⟩

end JsProof.Test262.ForOf.Sequence
