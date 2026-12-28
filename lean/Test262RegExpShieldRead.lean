import Test262RegExpShieldHeader

/-! Read complete statements before and after initialization of the
replacer. The subject is read by name. A pre-initialization call of
the replacer is outside this profile. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpShield
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)

def literal (word : String) : Option (Text × Text) := do
  let '/' :: raw := bytes word | none
  let '/' :: flags := raw.dropWhile (· != '/') | none
  let p := (raw.takeWhile (· != '/')).map Char.toNat
  let f := flags.map Char.toNat
  guard (RegExpNameReplace.compile p f).isSome
  return (p,f)

def value (cb : Option String) : Lex.Kind → Option (Option Text)
  | .text template => if cb.isNone then some (some template) else none
  | .word name => if cb = some name then some none else none
  | _ => none

def request (subject : String) (cb : Option String) : Reader Request
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word pat :: .lb ::
      .word "Symbol" :: .dot :: .word "replace" :: .rb :: .lp :: .word ref ::
      .comma :: term :: .rp :: .comma :: .text want :: .rp :: .semi :: ts => do
    guard (ref = subject)
    let (p,f) ← literal pat
    return (⟨p,f,← value cb term,want⟩,ts)
  | _ => none

def rows (subject : String) (cb : Option String) : Nat → Reader (List Request)
  | fuel+1,.word "assert" :: ts => do
    let (q,tail) ← request subject cb (.word "assert" :: ts)
    let (qs,rest) ← rows subject cb fuel tail
    return (q :: qs,rest)
  | _,ts => some ([],ts)

def scriptBody (ts : Tokens) : Option Program := do
  let (methods,pre) ← deletions 9 ts
  guard (!methods.isEmpty)
  let ((i,n),.word "var" :: .word a :: .gt :: .text sub :: .semi :: rest) ← loop pre | none
  guard (Realm.scriptIdentifier a ∧ a ≠ i)
  let (front,.word "var" :: .word b :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
      .word "return" :: .text result :: .semi :: .rc :: .semi :: endPart) ←
    rows a none rest.length rest | none
  guard (!front.isEmpty ∧ Realm.scriptIdentifier b ∧ b ≠ i ∧ b ≠ a)
  let (last,[]) ← rows a (some b) endPart.length endPart | none
  guard (!last.isEmpty)
  return ⟨⟨⟨a,b⟩,methods,n,sub⟩,front,result,last⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.scriptBody (ts.map (·.kind))

end JsProof.Test262.RegExpShield
