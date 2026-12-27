import Test262SearchEffects
import ObjectArrayCallbackTrace

/-! Byte-preserving punctuation pass for the callback profile.
The shared decimal lexer handles equality and numeric spelling. Assignment
and comparison tokens are distinguished before entering the existing
array readers. No genuine optional chain or question mark is accepted. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CallbackScripts
open Values

private inductive Mode where
  | code | line | block

private def rewrite : Nat → Mode → List Char → List Char → Option String
  | _, .block, [], _ => none
  | _, _, [], acc => some (String.ofList acc.reverse)
  | 0, _, _ :: _, _ => none
  | n+1, .line, c :: cs, acc =>
    if c = '\n' ∨ c = '\r' then rewrite n .code cs (c :: acc)
    else rewrite n .line cs (' ' :: acc)
  | n+1, .block, '*' :: '/' :: cs, acc => rewrite n .code cs (' ' :: ' ' :: acc)
  | n+1, .block, c :: cs, acc =>
    rewrite n .block cs ((if c = '\n' ∨ c = '\r' then c else ' ') :: acc)
  | n+1, .code, '/' :: '/' :: cs, acc => rewrite n .line cs (' ' :: ' ' :: acc)
  | n+1, .code, '/' :: '*' :: cs, acc => rewrite n .block cs (' ' :: ' ' :: acc)
  | _, .code, '?' :: _, _ | _, .code, '=' :: '>' :: _, _
  | _, .code, '>' :: '=' :: _, _ | _, .code, '<' :: '=' :: _, _ => none
  | n+1, .code, '=' :: '=' :: '=' :: cs, acc => rewrite n .code cs ('=' :: '=' :: '=' :: acc)
  | n+1, .code, '!' :: '=' :: '=' :: cs, acc => rewrite n .code cs ('=' :: '=' :: '!' :: acc)
  | n+1, .code, '=' :: '=' :: cs, acc => rewrite n .code cs ('=' :: '=' :: acc)
  | n+1, .code, '!' :: '=' :: cs, acc => rewrite n .code cs ('=' :: '!' :: acc)
  | n+1, .code, '=' :: cs, acc => rewrite n .code cs ('?' :: acc)
  | n+1, .code, '<' :: cs, acc => rewrite n .code cs ('!' :: acc)
  | n+1, .code, '+' :: '+' :: cs, acc => rewrite n .code cs ('.' :: '?' :: acc)
  | n+1, .code, c :: cs, acc => do
    if c = '\'' ∨ c = '"' then
      let (_,rest) ← Text.quoted c cs
      rewrite n .code rest ((cs.take (cs.length - rest.length)).reverse ++ c :: acc)
    else rewrite n .code cs (c :: acc)

private def restoreKind (cs : List Char) (line : Bool) : Lex.Kind → Option Lex.Kind
  | .question => if cs.head? == some '=' then some .gt else none
  | .gt => if cs.head? == some '>' then some .optional else none
  | .optional =>
    match cs with
    | '+' :: '+' :: _ => if line then none else some .question
    | _ => none
  | .bang => if cs.head? == some '<' then some (.logical .coalesce) else some .bang
  | .logical .coalesce => none
  | k => some k

private def restore (pos : Nat) (cs : List Char) : Lex.Tokens → Option Lex.Tokens
  | [] => some []
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => none
  | ⟨k,i,line⟩ :: ts => do
    let tail := cs.drop (i-pos)
    let token ← restoreKind tail line k
    return ⟨token,i,line⟩ :: (← restore i tail ts)

def lexAll (body : String) : Result Lex.Tokens := do
  let cs := bytes body
  if !cs.all (fun c => c.toNat < 128) then reject "syntax" "expected ASCII Script"
  let some masked := rewrite cs.length .code cs [] | reject "syntax" "invalid source"
  let ts ← Lex.lexAll masked
  let some tokens := restore 0 cs ts | reject "syntax" "invalid token or line break"
  return tokens

end JsProof.Test262.CallbackScripts
