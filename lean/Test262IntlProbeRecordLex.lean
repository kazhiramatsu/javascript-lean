import Test262PromiseMethodLex

/-!
Read short-circuit alternatives as one token. The only
template interpolations here are the local category and its local list.
Honor the ASI line restriction on the integer predicate's return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (Reader take)

abbrev Tokens := Runtime.Tokens

inductive Program where
  | week (keys : List Text)
  | direction (keys : List Text)
  | display (keys : List Text) (locale : Text) (extra : List Text)
  | plural (allowed : List Text)
  deriving Repr, Lean.ToExpr

namespace Read
def ascii (s : String) := (bytes s).map Char.toNat
def token (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '|','|'::t => some (.symbol (.word "||"),t)
  | '`',_ =>
    let message := bytes "Found ${category}, expected one of ${allowedValues}`"
    if cs.take message.length = message then some (.symbol (.word "#category"),cs.drop message.length)
    else none
  | _,_ => PromiseMethod.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (part,t) ← token line c cs
    return part.emit line (← scan n part.after t)

def finish : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => take [.rp,.semi] t
  | _ => none

def values : Nat → Reader (List Text)
  | n+1,⟨.str s,_⟩::t => do
    if let ⟨.rb,_⟩::u := t then return ([s],u)
    let (xs,u) ← values n (← take [.comma] t)
    return (s::xs,u)
  | _,_ => none

def keys (name : String) (message : Bool) : Reader (List Text) := fun ts => do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "Reflect",.dot,.word "ownKeys",
    .lp,.word name,.rp,.comma,.lb] ts
  let (xs,t) ← values 12 t
  let t ← if message then finish t else take [.rp,.semi] t
  return (xs,t)

def probe (name property : String) (ts : Tokens) : Option Tokens :=
  take [.word "verifyProperty",.lp,.word name,.comma,.str (ascii property),.comma,.lc] ts

def attributes (trailing : Bool) (ts : Tokens) : Option Tokens :=
  take ([.word "writable",.colon,.word "true",.comma,.word "enumerable",.colon,.word "true",.comma,
    .word "configurable",.colon,.word "true"] ++ (if trailing then [.comma] else []) ++ [.rc,.rp,.semi]) ts

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Intl record observation token"
end JsProof.Test262.IntlProbeRecord
