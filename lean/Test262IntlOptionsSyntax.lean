import Test262IntlConstructionSyntax
import ObjectIntlGetter

/-!
Only a single substitution of the bound option string is allowed in
assertion messages. No escapes, other substitutions, calls or tags can
be smuggled into this argument. Newline restrictions are checked using
the Script scanner's line bit for throw and =>.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptions
open Values Objects


open Objects.Intl (Service)
abbrev Tokens := Runtime.Tokens

private def messageTail : List Char → Option (List Char)
  | [] => none
  | '`'::t => some t
  | c::t => if c.toNat < 32 || 126 < c.toNat || c = '$' || c = '\\' then none else messageTail t

private def template : List Char → Option (List Char)
  | [] => none
  | '$'::'{'::'o'::'p'::'t'::'i'::'o'::'n'::'}'::t => messageTail t
  | c::t => if c.toNat < 32 || 126 < c.toNat || c = '$' || c = '\\' || c = '`' then none
    else template t

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    return ⟨.word "#option",line⟩::(← scan n false (← template cs))
  | n+1,line,c::cs => do
    let (part,rest) ← Runtime.Lex.read false line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 65536 then reject "syntax" "large Intl options script" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported Intl getter token"
  | some ts => .ok ts

inductive Form where
  | defined (seed : Bool) (name : Text)
  | computed (names : List Text)
  deriving Repr, Lean.ToExpr

def Form.keys : Form → List Text
  | .defined _ name => [name]
  | .computed names => names

def Form.make (name : Text) : Form → Intl.Options.Getter
  | .defined seed _ => ⟨.string name,false,seed⟩
  | .computed _ => ⟨.string name,true,false⟩

structure Program where
  service : Service
  omitted : Bool
  shape : Form
  deriving Repr, Lean.ToExpr

inductive Route where
  | main | plural | locale
  deriving Repr, Lean.ToExpr, DecidableEq

def route : Service → Route
  | .plural => .plural
  | .locale => .locale
  | _ => .main
end JsProof.Test262.IntlOptions
