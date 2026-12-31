import Test262FunctionMembershipLoopsProgram

/-! The two extra punctuators are single lexical tokens. The common scanner preserves restricted line boundaries through comments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<',_ => some (.symbol (.word "<"),cs)
  | '=','='::t => some (.symbol (.word "=="),t)
  | _,_ => Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩

def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)

def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "membershipLoops" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

abbrev Reader := Tokens → Option (Section × Tokens)

def numberAt (xs : List Lexeme) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t ← take xs ts | none
  return (n,t)

def counter (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberAt [.word "for",.lp,.word "let",.word "i",.eq,.number 0,
    .semi,.word "i",.word "<"] ts
  let t ← tight (← take [.semi,.word "i"] t)
  return (n,← take [.increment,.rp] t)

end JsProof.Test262.FunctionMembershipLoops
