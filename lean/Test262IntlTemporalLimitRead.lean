import Test262IntlTemporalLimitOperands

/-!
The output schedule has six separate or three paired invocations.
Consume the closing brace and require the end of the token stream.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open IntlDateFraction (take immediate arrow)
open JsProof.Test262.Runtime (Lexeme)

def many (m : Form) : List Step → Reader (List Expect)
  | [],t => some ([],t)
  | k::ks,t => do
    let (a,t) ← check m k t
    let (b,t) ← many m ks t
    return (a::b,t)

def compare (m : Form) (s : Shape) (ts : Tokens) : Option (List Expect × Tokens) := do
  let t ← if m.range then pairCall m s ts else single m s false ts
  let (a,t) ← many m (sites m s false) t
  let t ← if m.range then some t else single m s true t
  let (b,t) ← many m (sites m s true) t
  return (a ++ b,t)

def groups (m : Form) : List Shape → Tokens → Option (List Expect)
  | [],[⟨.rc,_⟩] => some []
  | [],_ => none
  | s::ss,t => do
    let (observed,t) ← compare m s t
    return observed ++ (← groups m ss t)

def parseAs (m : Form) (ts : Tokens) : Option Program := do
  let t ← if m.parts then helper m.range ts else some ts
  return ⟨m,← groups m shapes (← loop t)⟩

def parse (ts : Tokens) : Option Program :=
  if ts.head?.any (fun x => decide (x.lexeme = .word "function")) then
    parseAs ⟨false,true⟩ ts <|> parseAs ⟨true,true⟩ ts
  else parseAs ⟨false,false⟩ ts <|> parseAs ⟨true,false⟩ ts

end JsProof.Test262.IntlTemporalLimit
