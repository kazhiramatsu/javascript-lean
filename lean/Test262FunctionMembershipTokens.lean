import Test262FunctionMembershipCases
import Test262SmGeneratorSyntaxChunks

/-! Read the exact unflagged literal as a private token. A source word cannot contain the marker prefix. The only supported ASI sites precede a fresh statement on a later line or end the script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

def cut : List Char → List Char → Option (List Char)
  | [],ts => some ts
  | x::xs,y::ys => if x = y then cut xs ys else none
  | _,_ => none

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  if c = '/' then
    if let some t := cut (bytes "not-callable/") cs then
      some (.symbol (.word "#regexp"),t)
    else Runtime.Lex.read false line c cs
  else Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩

def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)

def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "functionMembership" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def finish : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩::t => some t
  | ⟨.word s,true⟩::t =>
    if ["assert","for","var","let"].contains s then some (⟨.word s,true⟩::t) else none
  | _ => none

def atom : Tokens → Option (Atom × Tokens)
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "undefined",_⟩::t => some (.missing,t)
  | ⟨.word "false",_⟩::t => some (.either false,t)
  | ⟨.word "true",_⟩::t => some (.either true,t)
  | ⟨.str s,_⟩::t => some (.string s,t)
  | _ => none

def elements : Nat → Tokens → Option (List Atom × Tokens)
  | n+1,ts => do
    let (v,t) ← atom ts
    if let some r := take [.rb] t then return ([v],r)
    let t ← take [.comma] t
    if let some r := take [.rb] t then return ([v],r)
    let (vs,r) ← elements n t
    return (v::vs,r)
  | _,_ => none

end JsProof.Test262.FunctionMembership
