import Test262RegExpNewMatcherRun
import Test262RegExpGuardScan

/-! Check every binding and occurrence in the replacement body.
A parameter cannot shadow the counter, returned object, outer
receiver, captured argument or any standard names used by the
script. Only the two global regexp literal forms are admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpNewMatcher.Parser
open TypedArrayBrands (Tokens Reader)
open RegExpIterator (Pattern)
open Values (Text)
open StringMatchCreation.Parser (counter)

def fresh (used : List String) (v : String) :=
  Realm.scriptIdentifier v && !("Symbol" :: "RegExp" :: "String" :: "TypeError" ::
    "assert" :: "undefined" :: "arguments" :: "eval" :: used).contains v

def literal : Reader Pattern
  | .word "/./g" :: ts => some (.dot,ts)
  | .word "/\\w/g" :: ts => some (.word,ts)
  | _ => none

structure Names where
  regexp : String
  count : String
  arg : String
  result : String
  receiver : String

def text : Reader (String × Text)
  | .word "var" :: .word s :: .gt :: .text str :: .semi :: rest => some ((s,str),rest)
  | _ => none

def bindings (rx calls : String) : Reader (Names × Text)
  | .word "var" :: .word arg :: .semi :: .word "var" :: .word result :: .gt :: .lc ::
      .rc :: .semi :: ts => do
    let ((s,v),xs) ← text ts
    guard (fresh [] rx && fresh [rx] calls && fresh [calls,rx] arg &&
      fresh [arg,calls,rx] result && fresh [result,arg,calls,rx] s)
    return ((⟨rx,calls,arg,result,s⟩,v),xs)
  | _ => none

def body (n : Names) : Tokens → Option Tokens
  | .word param :: .rp :: .lc :: .word target :: .gt :: .word value :: .semi ::
      .word add :: .question :: .semi :: .word "return" :: .word obj :: .semi ::
      .rc :: .semi :: ts => do
    guard (fresh [n.regexp,n.count,n.arg,n.result,n.receiver] param)
    guard (target = n.arg ∧ value = param ∧ add = n.count ∧ obj = n.result)
    return ts
  | _ => none

def shadowHeader : Reader (Pattern × Names × Text)
  | .word "var" :: .word rx :: .gt :: ts => do
    let (p,.semi :: ts) ← literal ts | none
    let (calls,ts) ← counter ts
    let ((n,s),ts) ← bindings rx calls ts
    let xs ← body n (← StringMatchCreation.Parser.install ts)
    return ((p,n,s),xs)
  | _ => none

end JsProof.Test262.RegExpNewMatcher.Parser
