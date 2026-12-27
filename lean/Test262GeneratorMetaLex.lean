import Test262GeneratorMetaSyntax

/-!
The Runtime lexer supplies boundaries and line terminators, including
inside comments. The additional !== token is matched as a whole.
Unquoted identifiers remain ASCII only.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

inductive Kind where
  | word (s : String)
  | number (n : Nat)
  | str (t : Text)
  | lp | rp | lb | rb | lc | rc | dot | colon | semi | comma
  | eq | plus | star | arrow | bang | different
  deriving Repr, Lean.ToExpr, DecidableEq

structure Token where
  kind : Kind
  line : Bool
  deriving Repr, Lean.ToExpr

abbrev Tokens := List Token
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def kind : Runtime.Lexeme → Option Kind
  | .word x => some (.word x)
  | .number n => some (.number n)
  | .str s => some (.str s)
  | .lp => some .lp
  | .rp => some .rp
  | .lb => some .lb
  | .rb => some .rb
  | .lc => some .lc
  | .rc => some .rc
  | .dot => some .dot
  | .colon => some .colon
  | .semi => some .semi
  | .comma => some .comma
  | .eq => some .eq
  | .plus => some .plus
  | .star => some .star
  | .arrow => some .arrow
  | .bang => some .bang
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'!'::'='::'='::rest => do
    return ⟨.different,line⟩ :: (← scan n false rest)
  | n+1,line,c::cs => do
    let (a,rest) ← Runtime.Lex.read false line c cs
    match a with
    | .space after => scan n after rest
    | .symbol t =>
      let k ← kind t
      return ⟨k,line⟩ :: (← scan n false rest)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported generator metadata token"

namespace Read

def take : List Kind → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.kind then take ks ts else none

def word : Reader String
  | ⟨.word x,_⟩::ts => some (x,ts)
  | _ => none

def name : Reader String
  | ⟨.word x,_⟩::ts =>
    if Realm.scriptIdentifier x && x != "isConstructor" then some (x,ts) else none
  | _ => none

def datum : Reader Datum
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | _ => none

def boolean : Reader Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def property : Reader Key
  | ⟨.str s,_⟩::ts => some (.string s,ts)
  | ts => do return (tag,← take [.word "Symbol",.dot,.word "toStringTag"] ts)

def method : Reader Method
  | ⟨.word "next",_⟩::ts => some (.next,ts)
  | ⟨.word "return",_⟩::ts => some (.leave,ts)
  | ⟨.word "throw",_⟩::ts => some (.raise,ts)
  | _ => none

def finish : Tokens → Option Tokens
  | ⟨.semi,_⟩::ts => some ts
  | [] => some []
  | _ => none

def close : Tokens → Option Tokens
  | ⟨.semi,_⟩::⟨.rc,_⟩::ts | ⟨.rc,_⟩::ts => some ts
  | _ => none

def label (ts : Tokens) : Option Tokens := do
  if let ⟨.comma,_⟩::⟨.str _,_⟩::rest := ts then return ← take [.rp] rest
  take [.rp] ts

def arguments : Nat → Reader (List Datum)
  | _,⟨.rp,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← datum ts
    if let some rest := take [.comma] ts then
      let (args,tail) ← arguments n rest
      return (v::args,tail)
    return ([v],← take [.rp] ts)

end Read
end JsProof.Test262.GeneratorMeta
