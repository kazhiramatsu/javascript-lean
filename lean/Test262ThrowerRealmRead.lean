import Test262ThrowerRealmTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ThrowerRealm
open BoundInvocation (Input distinct)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def decode : Input → Option Program
  | .word "var" :: .word portal :: .eq :: ts => do
    let .word here :: .eq :: more ← consume [.word "$262",.dot,.word "createRealm",
      .lp,.rp,.dot,.word "global",.semi,.word "var"] ts | none
    let head ← consume ([.word "function",.lp,.rp,.lc] ++ bodyTokens ++ [.rc,.lp,.rp,.semi]) more
    let ((a,first),rest) ← dynamic portal head
    let ((b,second),tail) ← dynamic portal rest
    let frames := Frames.mk here a b
    let (x,l) ← descriptor frames tail
    let (y,m) ← descriptor frames l
    let (z,n) ← descriptor frames m
    guard (distinct [portal,here,a,b,x.1,y.1,z.1])
    return ⟨first,second,← assertions portal [x,y,z] 32 n⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (BoundInvocation.safeReturn ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    BoundInvocation.safeReturn ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ThrowerRealm
