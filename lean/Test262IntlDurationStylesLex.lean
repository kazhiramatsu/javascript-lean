import Test262IntlDurationStylesProgram
import Test262IntlDurationPowerLex

/-!
Diagnostics are complete closed templates over one initialized string or precision variable. A # marker is not an identifier accepted by this reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Axis)
open Intl.Duration.Styles (Form)
abbrev Tokens := Runtime.Tokens

def conflictMessage (f : Form) :=
  "${invalidStyle} is an invalid style option value when following a unit with \\\"" ++
  f.name ++ "\\\" style`"

def defaultMessage (k : Axis) :=
  k.name ++ " default value should be '" ++ (predicted k).name ++
    "' when following any ${numericLikeStyle}-styled unit`"

def precisionMessage := "${fractionalDigits} is supported by DurationFormat`"

def messages : List (String × String) :=
  ("digits",precisionMessage) ::
    numericLike.map (fun f => (f.name,conflictMessage f)) ++
    trail.map (fun k => (k.name,defaultMessage k))

def title (cs : List Char) : Option (Lexeme × List Char) :=
  messages.findSome? fun m => do
    return (.word ("#" ++ m.1),← IntlDurationPower.consume (bytes m.2) cs)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (m,rest) ← title cs
    return ⟨m,line⟩::(← scan fuel false rest)
  | fuel+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan fuel p.after t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large option script" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported duration style token"
  | some ts => .ok ts

end JsProof.Test262.IntlDurationStyles
