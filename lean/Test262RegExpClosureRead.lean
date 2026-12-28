import Test262RegExpClosureSyntax
import Test262RegExpProtocolRead

/-! Symbolic calls on named receivers. A saved result is checked only
after the assignment, while a direct assertion checks the returned
completion. Ordinary assertion operands are evaluated left to right. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpClosures.Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (blockEnd close)
open BoxedMethod.Parser (literal)
open RegExpProtocol.Parser (computed error assertion)

def argument : Reader Term
  | .rp :: xs => some (.datum .undef,xs)
  | ts => do
    let (d,.rp :: xs) ← literal ts | none
    return (.datum d,xs)

def request (k : RegExpProtocol.Kind) : Reader Request
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => do
    let .dot :: .word "call" :: .lp :: .word name :: tail ← computed k xs | none
    guard (safe name)
    match tail with
    | .rp :: rest => return (⟨name,true,.datum .undef⟩,rest)
    | .comma :: more =>
      let (arg,rest) ← argument more
      return (⟨name,true,arg⟩,rest)
    | _ => none
  | .word name :: xs => do
    guard (safe name)
    let .lp :: tail ← computed k xs | none
    let (arg,rest) ← argument tail
    return (⟨name,false,arg⟩,rest)
  | _ => none

def observation (k : RegExpProtocol.Kind) : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (call,tail) ← request k xs
    return (.use call (.result (.failure (← error name))),← close none (← blockEnd tail))
  | .word "assert" :: .dot :: .word name :: .lp :: xs => do
    if let some (call,.comma :: tail) := request k xs then
      let (want,rest) ← assertion name tail
      return (.use call (.result want),rest)
    guard (name = "sameValue")
    let (lhs,.comma :: tail) ← value {} xs | none
    let (rhs,rest) ← value {} tail
    return (.equal lhs rhs,← close none rest)
  | .word name :: .gt :: ts => do
    guard (safe name)
    let (call,.semi :: tail) ← request k ts | none
    return (.use call (.save name),tail)
  | ts => do
    let (call,.semi :: tail) ← request k ts | none
    return (.use call (.result .ignore),tail)

def plain (ts : Tokens) : Option (Statement × Tokens) := do
  let (cmd,tail) ← command {} ts
  return (.command cmd,tail)

def statement (k : RegExpProtocol.Kind) (ts : Tokens) :=
  declaration ts <|> observation k ts <|> helper ts <|> plain ts

def read (k : RegExpProtocol.Kind) : Nat → Tokens → Option Program
  | _,[] => some []
  | fuel+1,ts => do
    let (stmt,tail) ← statement k ts
    return stmt :: (← read k fuel tail)
  | _,_ => none

def uses : Program → Bool
  | [] => false
  | .use .. :: _ => true
  | _ :: xs => uses xs

def asserts : Program → Bool
  | [] => false
  | .equal .. :: _ => true
  | .use _ (.result (.failure _)) :: _
  | .use _ (.result (.same _)) :: _
  | .use _ (.result .nonNull) :: _ => true
  | _ :: xs => asserts xs

def parse (k : RegExpProtocol.Kind) (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let xs := ts.map Lex.Token.kind
  let p ← read k xs.length xs
  guard (uses p && asserts p)
  return p

end JsProof.Test262.RegExpClosures.Parser
