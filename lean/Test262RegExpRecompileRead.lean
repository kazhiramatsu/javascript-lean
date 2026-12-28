import Test262RegExpRecompileTerms

/-! One var binding and a nonempty list of commands. The complete
block of every assertion thunk consists of a single compile call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.RegExpRecompile
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)

def descriptor (name : String) : Reader Command
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word r :: .comma ::
    .text field :: .comma :: .lc :: .word "value" :: .colon :: .decimal n :: .comma ::
    .word "writable" :: .colon :: .word "false" :: .rc :: .rp :: .semi :: xs => do
    guard (r = name ∧ Objects.Key.string field = Objects.RegExpExec.lastKey ∧ n ≤ 2^53)
    return (.action (.lock n),xs)
  | _ => none

def command (name : String) : Reader Command
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => thrown name xs
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word r :: .dot :: xs => do
    guard (r = name)
    let (a,tail) ← query xs
    return (.action a,tail)
  | .word r :: .dot :: .word "lastIndex" :: .gt :: .decimal n :: .semi :: xs => do
    guard (r = name ∧ n ≤ 2^53)
    return (.action (.position n),xs)
  | .word "Object" :: xs => descriptor name (.word "Object" :: xs)
  | ts => do
    let (c,.semi :: tail) ← call name .normal ts | none
    return (c,tail)

def body (name : String) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | n+1,ts => do
    let (c,xs) ← command name ts
    return c :: (← body name n xs)
  | 0,_ => none

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word rx :: .semi :: ts => do
    guard (legal name && !ts.isEmpty)
    return ⟨name,← literal rx,← body name ts.length ts⟩
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpRecompile
