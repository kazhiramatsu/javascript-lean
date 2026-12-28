import Test262RegExpLegacyReuseRun
import Test262RegExpUnicodeScan

/-! ASI is permitted at EOF and at a new assertion only when its
token carries a preceding line terminator. No other token can start
a statement in the tail. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpLegacyReuse
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser

def boundary : Lex.Tokens → Option Lex.Tokens
  | [] => some []
  | ⟨.semi,_,_⟩ :: tail => some tail
  | ⟨.word "assert",pos,true⟩ :: xs => some (⟨.word "assert",pos,true⟩ :: xs)
  | _ => none

def close : Lex.Tokens → Option Lex.Tokens
  | ⟨.rp,_,_⟩ :: xs
  | ⟨.comma,_,_⟩ :: ⟨.text _,_,_⟩ :: ⟨.rp,_,_⟩ :: xs => boundary xs
  | _ => none

def call (name : String) (truth : Bool) : Lex.Tokens → Option (Row × Lex.Tokens)
  | ⟨.word k,_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word "test",_,_⟩ :: ⟨.lp,_,_⟩ ::
    ⟨.text s,_,_⟩ :: ⟨.rp,_,_⟩ :: xs => do
    guard (k = name)
    return (⟨s,truth⟩,← close xs)
  | _ => none

def rows (name : String) : Nat → Lex.Tokens → Option (List Row)
  | _,[] => some []
  | k+1,⟨.word "assert",_,_⟩ :: ⟨.lp,_,_⟩ :: xs => do
    let (truth,ts) := match xs with
      | ⟨.bang,_,_⟩ :: tail => (false,tail)
      | _ => (true,xs)
    let (r,tail) ← call name truth ts
    return r :: (← rows name k tail)
  | _,_ => none

def read : Lex.Tokens → Option Program
  | ⟨.word decl,_,_⟩ :: ⟨.word name,_,_⟩ :: ⟨.gt,_,_⟩ :: ⟨.word rx,_,_⟩ :: ts => do
    guard (decl = "let" ∨ decl = "const")
    guard (RegExpWord.Parser.fresh [] name)
    let p ← RegExpLegacy.literal rx
    let tail ← boundary ts
    guard (!tail.isEmpty)
    return ⟨name,decide (decl = "let"),p,← rows name tail.length tail⟩
  | _ => none
end Parser
def parse := Parser.read

theorem boundary_required (pos : Nat) (line : Bool) (xs : Lex.Tokens) :
    (Parser.boundary (⟨.word "assert",pos,line⟩ :: xs)).isSome = line := by cases line <;> rfl

end JsProof.Test262.RegExpLegacyReuse
