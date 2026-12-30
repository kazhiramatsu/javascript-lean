import Test262RegExpExecIdentityRun

/-! One var declaration remains visible to the second loop. Both
exec methods capture that binding rather than reading the formal or
an unbound name. Retain all arrow and return line restrictions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecIdentity
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text)
open RegExpCallableResult (matchPath)
open RegExpIterator (functionPrototype)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpExecFallback (Atom Expected loop Looped looped start)
open PrimitiveHome (key)
open RegExpExecFallback.Parser (atoms borrowed throws)
abbrev lexAll := RegExpArrowScan.lexAll

def safe (n : String) := RegExpStrictReset.safe ["Symbol","RangeError"] n

def firstLoop : Reader (String × List Atom)
  | .word "for" :: .lp :: .word "var" :: .word name :: .word "of" :: .lb :: ts => do
    guard (safe name)
    let (as',xs) ← atoms 12 ts
    return ((name,as'),xs)
  | _ => none

def second (name : String) : Reader (List Atom)
  | .word "for" :: .lp :: .word id :: .word "of" :: .lb :: ts => do
    guard (name = id)
    atoms 12 ts
  | _ => none

def openObject : Reader Unit
  | .lc :: .word "get" :: .word "global" :: .lp :: .rp :: .lc :: .word "return" ::
    .word "false" :: .semi :: .rc :: .comma :: .word "exec" :: .lp :: ts => some ((),ts)
  | _ => none

def methodEnd (name : String) : Reader Text
  | .word arg :: .rp :: .lc :: .word "return" :: .word result :: .semi :: .rc :: .rc ::
    .comma :: .text s :: .rp :: ts => do
    guard (safe arg = true ∧ name ≠ arg ∧ name = result)
    return (s,ts)
  | _ => none

def invoke (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (_,ts) ← borrowed ts
  let (_,ts) ← openObject ts
  methodEnd name ts

def assertion (name : String) : Reader Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (s,.comma :: .word expected :: .rp :: .semi :: .rc :: rest) ← invoke name ts | none
    guard (name = expected)
    return (s,rest)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ((name,values),tail) ← firstLoop (ts.map Lex.Token.kind)
  let (a,tail) ← assertion name tail
  let (more,tail) ← second name tail
  let (k,.lc :: tail) ← throws tail | none
  let (b,[.semi,.rc,.rp,.semi,.rc]) ← invoke name tail | none
  return ⟨values,a,more,b,k⟩

end JsProof.Test262.RegExpExecIdentity
