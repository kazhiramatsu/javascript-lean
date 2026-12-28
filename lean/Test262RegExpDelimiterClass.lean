import Test262RegExpDelimiterScan
import Test262RegExpContext

/-! ECMA-262 (2025) §§22.2.1 and 22.2.2.9. The backspace
ClassEscape has a code unit value, unlike the word boundary
outside a class. The legacy identity escape for a colon is only
used in the mode without Unicode flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDelimiter
open RegExpSyntax (Chars Reader)
open Objects.RegExpCore (Class Member)
open Objects.RegExpContext (Term)

def member : Reader Member
  | '\\' :: 'b' :: ts => some (.atom (.literal 8),ts)
  | '\\' :: '/' :: ts => some (.atom (.literal 47),ts)
  | '\\' :: ':' :: ts => some (.atom (.literal 58),ts)
  | '\\' :: 'c' :: c :: ts => do
    guard (('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z'))
    return (.atom (.literal (c.toNat % 32)),ts)
  | '\\' :: c :: ts => do
    if c = 'u' ∨ c = 'x' ∨ c = '0' then
      guard (c ≠ 'u' ∨ ts.head? ≠ some '{')
      let ([u],n) ← Values.Text.chunk '\\' (c :: ts) | none
      return (.atom (.literal u),(c :: ts).drop n)
    return (← RegExpSyntax.escaped c,ts)
  | ts => RegExpSyntax.part ts

def interval (x : Member) : Reader Member
  | '-' :: ']' :: ts => some (x,'-' :: ']' :: ts)
  | '-' :: ts => do
    let .atom (.literal lo) := x | none
    let (.atom (.literal hi),tail) ← member ts | none
    guard (lo ≤ hi)
    return (.range lo hi,tail)
  | ts => some (x,ts)

def members : Nat → Reader (List Member)
  | _,']' :: ts => some ([],ts)
  | n+1,ts => do
    let (x,tail) ← member ts
    let (part,tail) ← interval x tail
    let (rest,tail) ← members n tail
    return (part :: rest,tail)
  | _,_ => none

def characterClass (ts : Chars) : Option (Class × Chars) := do
  let (negative,tail) := match ts with | '^' :: rest => (true,rest) | _ => (false,ts)
  let (parts,rest) ← members tail.length tail
  return (⟨parts,negative⟩,rest)

def atom : Reader Term
  | '[' :: ts => do
    let (set,tail) ← characterClass ts
    return (.basic (.one set),tail)
  | '\\' :: '/' :: ts => some (RegExpContext.Syntax.literal 47,ts)
  | '\\' :: ':' :: ts => some (RegExpContext.Syntax.literal 58,ts)
  | ts => RegExpContext.Syntax.atom ts

theorem backspace (ts : Chars) :
    member ('\\' :: 'b' :: ts) = some (.atom (.literal 8),ts) ∧
    member ('\\' :: '\\' :: 'b' :: ts) = some (.atom (.literal 92),'b' :: ts) := ⟨rfl,rfl⟩

theorem as_endpoint (ts : Chars) :
    interval (.atom (.literal 8)) ('-' :: 'A' :: ts) = some (.range 8 65,ts) ∧
    interval (.atom (.literal 65)) ('-' :: '\\' :: 'b' :: ts) = none := ⟨rfl,rfl⟩

theorem before_class :
    characterClass ['\\','b',']','x'] =
      some (⟨[.atom (.literal 8)],false⟩,['x']) := rfl

end JsProof.Test262.RegExpDelimiter
