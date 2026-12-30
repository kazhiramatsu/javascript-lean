import Test262IdentifierPropsLayout

/-!
Read an IdentifierName in property position. The lexical distinction
from a binding is essential for keywords and literal tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierProps
open JsProof.Values (Text)
open JsProof.Objects
open Directive (key number)
open JsProof.Test262.Runtime (Token Tokens Lexeme Input)

/-- The less-than token has a mandatory following gap in this fragment.
No identifier can spell this synthetic operator token. -/
def step (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  if c = '<' then
    if cs.head?.any whitespace then some (.symbol (.word "<"),cs) else none
  else Runtime.Lex.read false line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    let (p,t) ← step line c cs
    return p.emit line (← scan fuel p.after t)

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Runtime.Lex.Part} :
      step line c cs = some (p,t) → Scanned p.after t ts → Scanned line (c::cs) (p.emit line ts)

theorem sound (ok : scan fuel line cs = some ts) : Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ _ ih =>
    cases cs with
    | nil => cases ok;exact .done
    | cons c cs =>
      obtain ⟨⟨p,t⟩,part,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨more,read,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact .next part (ih read)

def lex (s : String) : JsProof.Result Tokens :=
  match scan ((bytes s).length+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "key" "unsupported object table token"

theorem scanned {s ts} (ok : lex s = .ok ts) : Scanned false (bytes s) ts := by
  unfold lex at ok
  cases run : scan ((bytes s).length+1) false (bytes s) with
  | none => rw [run] at ok;cases ok
  | some _ => rw [run] at ok;cases ok;exact sound run

def ascii (x : String) : Text := (bytes x).map Char.toNat

def safe (x : Text) :=
  x.head?.any (fun n => decide (65 ≤ n ∧ n ≤ 90 ∨ 97 ≤ n ∧ n ≤ 122)) &&
  !["constructor","hasOwnProperty","isPrototypeOf","propertyIsEnumerable","toString",
      "toLocaleString","valueOf"].any (fun k => decide (x = ascii k))

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | x::xs,t::ts => if x = t.lexeme then take xs ts else none
  | _,_ => none

def label : Tokens → Option (Text × Tokens)
  | ⟨.word s,_⟩::t => some (ascii s,t)
  | _ => none

def string : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

end JsProof.Test262.IdentifierProps
