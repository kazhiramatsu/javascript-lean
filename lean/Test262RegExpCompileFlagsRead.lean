import Test262RegExpCompileFlagsRun

/-! One fresh lexical binding followed by any nonempty list of paired
compile and flags observations, with a primitive pattern and flag text. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.RegExpCompileFlags
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)

def after (name : String) : Reader Values.Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word k :: .dot ::
    .word "flags" :: .comma :: .text f :: xs => do
    guard (name = k)
    return (f,← BigIntMethod.Parser.close none xs)
  | _ => none

def command (name : String) : Reader Step
  | .word k :: .dot :: .word "compile" :: .lp :: .text s :: .comma ::
    .text f :: .rp :: .semi :: xs => do
    guard (name = k)
    let (expected,tail) ← after name xs
    return (⟨s,f,expected⟩,tail)
  | _ => none

def body (name : String) : Nat → Tokens → Option (List Step)
  | _,[] => some []
  | n+1,ts => do
    let (a,xs) ← command name ts
    return a :: (← body name n xs)
  | 0,_ => none

def read : Tokens → Option Program
  | .word "let" :: .word name :: .gt :: .word pattern :: .semi :: xs => do
    guard (RegExpRecompile.Parser.legal name && !xs.isEmpty)
    let lit ← RegExpModifier.spelling pattern
    return ⟨name,⟨lit.pattern,lit.code⟩,← body name xs.length xs⟩
  | _ => none
end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpCompileFlags
