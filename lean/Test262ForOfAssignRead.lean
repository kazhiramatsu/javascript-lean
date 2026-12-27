import Test262ForOfAssignClose
import Test262ForOfAssignData

/-!
Recognize the single escaped spelling of async before normalizing
the name. Bare unescaped async of does not satisfy the for-of head
lookahead. A member expression and a parenthesized identifier do.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Target
open JsProof.Test262.Runtime (Lexeme)
open JsProof.Test262.Runtime.Lex (Part)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)

def escapedAsync := Lexeme.word "\\u0061sync"

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '\\','u'::'0'::'0'::'6'::'1'::'s'::'y'::'n'::'c'::cs =>
    if cs.head?.any idPart then none else some (.symbol escapedAsync,cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,tail) ← piece line c cs
    let more ← scan n p.after tail
    pure (p.emit line more)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "for-of-target" "unsupported target token"

inductive Program where
  | assigned (lhs : Target) (x want : Scalar) (count : Option Nat)
  | setter (nested : Bool) (x : Scalar) (visits returns : Nat)
  deriving Lean.ToExpr

def singletonInput (ts : Tokens) : Option (Scalar × Tokens) := do
  let (v,ts) ← Completions.literal (← take [.word "of",.lb] ts)
  pure (v,← take [.rb,.rp] ts)

def compare (lhs : List Lexeme) (ts : Tokens) : Option (Scalar × Tokens) := do
  let (w,ts) ← Completions.literal (← take (Completions.same ++ lhs ++ [.comma]) ts)
  pure (w,← take [.rp,.semi] ts)

def asyncField : List Lexeme := [.word "async",.dot,.word "x"]
def yField : List Lexeme := [.word "x",.dot,.word "y"]

def asyncTarget (ts : Tokens) : Option Program := do
  let (lhs,ref,ts) ← if let some tail := take [.word "let",.word "async",.semi,
      .word "for",.lp] ts then do
    let ts ← take [.lp,.word "async",.rp] tail <|> take [escapedAsync] tail
    pure (Target.name,[Lexeme.word "async"],ts)
  else do
    let ts ← take [.word "var",.word "async",.eq,.lc,.word "x",.colon] ts
    let (old,ts) ← Completions.literal ts
    let ts ← take ([.rc,.semi,.word "for",.lp] ++ asyncField) ts
    pure (.field (some (.primitive old.datum)) (key "x"),asyncField,ts)
  let (x,ts) ← singletonInput ts
  let (w,[]) ← compare ref (← semi ts) | none
  pure (.assigned lhs x w none)

def ordinaryTarget (ts : Tokens) : Option Program := do
  let ts ← initializeVar "iterCount" (.number 0) ts
  let ts ← take [.word "var",.word "x"] ts
  let member := take [.eq,.lc,.rc] ts
  let ts ← take [.semi,.word "for",.lp] (member.getD ts)
  let (lhs,ref,ts) ← if member.isSome then do
    pure (Target.field none (key "y"),yField,← take yField ts)
  else do
    pure (.name,[Lexeme.word "x"],← take [.lp,.word "x",.rp] ts)
  let (x,ts) ← singletonInput ts
  let (w,ts) ← compare ref (← take [.lc] ts)
  let (n,[]) ← assertion "iterCount" (← take [.rc] (← addOne "iterCount" ts)) | none
  pure (.assigned lhs x w (some n))

end JsProof.Test262.ForOf.Target
