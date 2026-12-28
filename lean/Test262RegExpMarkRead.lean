import Test262RegExpMark
import Test262RegExpIdentityInput

/-! The only supported automatic semicolon inserted by this reader is
between a finished call and a subsequent assertion beginning on a new
line. No call expression can absorb that identifier as a continuation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMark.Parser
open TypedArrayBrands (Reader Tokens)

def localName (extra : List String) := RegExpIdentity.Parser.localName
  (["Symbol","Object","Test262Error","SyntaxError"] ++ extra)

def rhs : Reader RHS
  | .word "true" :: ts => some (.primitive (.flag true),ts)
  | .word "false" :: ts => some (.primitive (.flag false),ts)
  | .word "null" :: ts => some (.primitive .null,ts)
  | .decimal n :: ts => if n ≤ 9007199254740991 then some (.primitive (.number (.ofNat n)),ts) else none
  | .text s :: ts => some (.primitive (.text s),ts)
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol,ts)
  | .lb :: .rb :: ts => some (.array,ts)
  | .word "RegExp" :: ts => some (.intrinsic,ts)
  | _ => none

def key : Reader Target
  | .lb :: .word "Symbol" :: .dot :: .word "match" :: .rb :: .gt :: ts => some (.marker,ts)
  | .dot :: .word "constructor" :: .gt :: ts => some (.constructor,ts)
  | _ => none

def statement (name : String) : Reader Edit
  | .word target :: ts => do
    guard (name = target)
    let (field,ts) ← key ts
    let (v,.semi :: rest) ← rhs ts | none
    return (⟨field,v⟩,rest)
  | _ => none

def kinds (closed : Bool) : Lex.Tokens → Tokens
  | [] => []
  | t :: ts =>
    let next := match t.kind with | .rp => true | _ => false
    let tail := t.kind :: kinds next ts
    match t.kind with
    | .word "assert" => if closed && t.line then .semi :: tail else tail
    | _ => tail

theorem joined (n : Nat) (ts : Lex.Tokens) :
    kinds true (⟨.word "assert",n,false⟩ :: ts) = .word "assert" :: kinds false ts := rfl

theorem separated (n : Nat) (ts : Lex.Tokens) :
    kinds true (⟨.word "assert",n,true⟩ :: ts) = .semi :: .word "assert" :: kinds false ts := rfl

end JsProof.Test262.RegExpMark.Parser
