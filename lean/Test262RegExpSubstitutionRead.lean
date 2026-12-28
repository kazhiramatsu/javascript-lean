import Test262RegExpSubstitutionRun

/-! Subject and replacement operands are independent, including
the default undefined value for either omitted argument. A borrowed
invocation consumes its own receiver before those two operands. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSubstitution
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open RegExpProtocol (Target Operand)
open RegExpProtocol.Parser (declaration computed error operand argument assertion)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def absent := Operand.primitive .undef

def arguments (target : Target) (ref : Option String) :
    Reader (Target × Operand × Operand)
  | .rp :: xs => some ((target,absent,absent),xs)
  | ts => do
    let (s,tail) ← operand ref ts
    match tail with
    | .rp :: xs => return ((target,s,absent),xs)
    | .comma :: xs =>
      let (v,rest) ← argument ref xs
      return ((target,s,v),rest)
    | _ => none

def borrowed (ref : Option String) : Reader (Target × Operand × Operand)
  | .rp :: xs => some ((.borrowed absent,absent,absent),xs)
  | ts => do
    let (self,tail) ← operand ref ts
    match tail with
    | .rp :: xs => return ((.borrowed self,absent,absent),xs)
    | .comma :: xs => arguments (.borrowed self) ref xs
    | _ => none

def application (ref : Option String) : Reader (Target × Operand × Operand)
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => do
    let .dot :: .word "call" :: .lp :: tail ← computed .replace xs | none
    borrowed ref tail
  | .word pattern :: xs => do
    let pat ← RegExpSyntax.literal pattern
    let .lp :: tail ← computed .replace xs | none
    arguments (.literal pat) ref tail
  | _ => none

def row (ref : Option String) : Reader Row
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((t,v,repl),tail) ← application ref xs
    return (⟨t,v,repl,.failure (← error name)⟩,← close none (← blockEnd tail))
  | .word "assert" :: .dot :: .word name :: .lp :: xs => do
    let ((t,v,repl),.comma :: tail) ← application ref xs | none
    let (want,rest) ← assertion name tail
    return (⟨t,v,repl,want⟩,rest)
  | _ => none

def more (ref : Option String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | fuel+1,ts => do
    let (r,tail) ← row ref ts
    return r :: (← more ref fuel tail)
  | _,_ => none

def read (ts : Tokens) : Option Program := do
  let ((name,fs),xs) ← declaration ts
  let (x,tail) ← row name xs
  return ⟨fs,x :: (← more name tail.length tail)⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpSubstitution
