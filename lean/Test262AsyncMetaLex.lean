import Test262AsyncMetaBody
import Test262Source

/-!
Comments and line terminators are preserved by the common Runtime
scanner. Only the final identity loop additionally needs decimal BigInt
tokens. They have no legacy leading zeros and require an identifier
boundary. The contextual async function prefix cannot contain a newline.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncMeta
open Values (Datum Text)
open Objects (Key)

inductive Kind where
  | word (word : String)
  | str (text : Text)
  | number (n : Nat)
  | bigint (n : Nat)
  | lp | rp | lb | rb | lc | rc | star | dot | colon | semi | eq | bang | comma
  deriving Repr, DecidableEq, Lean.ToExpr

structure Token where
  kind : Kind
  line : Bool
  deriving Repr, Lean.ToExpr

abbrev Tokens := List Token
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def convert : Runtime.Lexeme → Option Kind
  | .word x => some (.word x)
  | .str s => some (.str s)
  | .number n => some (.number n)
  | .lp => some .lp
  | .rp => some .rp
  | .lb => some .lb
  | .rb => some .rb
  | .lc => some .lc
  | .rc => some .rc
  | .star => some .star
  | .dot => some .dot
  | .colon => some .colon
  | .semi => some .semi
  | .eq => some .eq
  | .bang => some .bang
  | .comma => some .comma
  | _ => none

def bigTail (n : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | 'n' :: tail => if tail.head?.any idPart then none else some (n,tail)
  | c :: cs =>
    if digit c then bigTail (n*10+(c.toNat-48)) cs else none

def decimalBig (c : Char) (cs : List Char) : Option (Nat × List Char) := do
  guard (digit c && (c != '0' || !cs.head?.any digit))
  bigTail (c.toNat-48) cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c :: cs => do
    match decimalBig c cs with
    | some (n,rest) => pure (⟨.bigint n,line⟩ :: (← scan fuel false rest))
    | none =>
      let (part,rest) ← Runtime.Lex.read false line c cs
      match part with
      | .space after => scan fuel after rest
      | .symbol t =>
        let k ← convert t
        pure (⟨k,line⟩ :: (← scan fuel false rest))

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported async generator metadata token"

def take : List Kind → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.kind then take ks ts else none

def word : Reader String
  | ⟨.word x,_⟩::ts => some (x,ts)
  | _ => none

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (x,ts) ← word ts
  guard (["AsyncGeneratorFunction","AsyncGeneratorFunctionPrototype","AsyncGenerator",
    "AsyncGeneratorPrototype","AsyncIteratorPrototype","instance","agDecl","agExpr",
    "g","generator","getAsyncIterator"].contains x)
  pure (x,ts)

def literal : Reader Datum
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | ⟨.bigint n,_⟩::ts => some (.big n,ts)
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | _ => none

def property : Reader Key
  | ⟨.str s,_⟩::ts => some (.string s,ts)
  | ⟨.word "Symbol",_⟩::⟨.dot,_⟩::⟨.word "toStringTag",_⟩::ts => some (GeneratorMeta.tag,ts)
  | ⟨.word "Symbol",_⟩::⟨.dot,_⟩::⟨.word "asyncIterator",_⟩::ts => some (selfKey,ts)
  | _ => none

def finish : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩ :: ts => some ts
  | t :: ts =>
    match t.kind with
    | .rc => some (t :: ts)
    | .word _ => if t.line then some (t :: ts) else none
    | _ => none

def endAssertion : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ts => finish ts
  | ⟨.rp,_⟩ :: ts => finish ts
  | _ => none

def asyncPrefix : Tokens → Option Tokens
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ts => some ts
  | _ => none

end JsProof.Test262.AsyncMeta
