import ObjectTemporalPayload
import Test262AsyncMetaLex
import Test262TemporalBuiltin

/-!
Use Runtime's comment and line tracking together with the decimal BigInt
reader. In particular, 123n is not a Number followed by an identifier.
The restricted ArrowFunctions must keep the arrow on the same line as
the closing parenthesis, including when there is an intervening comment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalLex
open Values

inductive Atom where
  | js (token : Runtime.Lexeme)
  | big (n : Nat)
  deriving Lean.ToExpr

structure Token where
  atom : Atom
  line : Bool
  deriving Lean.ToExpr

abbrev Tokens := List Token
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if let some (n,t) := AsyncMeta.decimalBig c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal token"

def take : List Runtime.Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | x::xs,⟨.js k,_⟩::ts => if x = k then take xs ts else none
  | _,_ => none

def word : Reader String
  | ⟨.js (.word x),_⟩::ts => some (x,ts)
  | _ => none

def string : Reader Text
  | ⟨.js (.str s),_⟩::ts => some (s,ts)
  | _ => none

def name (ts : Tokens) : Option (String × Tokens) := do
  let (s,t) ← string ts
  guard (s.all (· < 128))
  return (String.ofList (s.map Char.ofNat),t)

def arrow : Tokens → Option Tokens
  | ⟨.js .arrow,false⟩::ts => some ts
  | _ => none

def endTest : Tokens → Option Tokens
  | ⟨.js .comma,_⟩::⟨.js (.str _),_⟩::ts => take [.rp,.semi] ts
  | ts => take [.rp,.semi] ts

def family (ts : Tokens) : Option (Objects.Temporal.Family × Tokens) := do
  let (x,t) ← word (← take [.word "Temporal",.dot] ts)
  return (← Objects.Temporal.Family.fromName x,t)

end JsProof.Test262.TemporalLex
