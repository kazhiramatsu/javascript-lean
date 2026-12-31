import Test262FunctionApplyVectorsResults

/-! Only a literal zero divided by zero uses a bare slash. Both comment forms keep the normal lexer behavior, including line boundaries in restricted productions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)
open FunctionCallVectors (primitive sameStart message startFunction count catchLoop family opening)

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (JsProof.Test262.Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<',_ => some (.symbol (.word "<"),cs)
  | '?',_ => some (.symbol (.word "?"),cs)
  | '/',('/'::_) | '/',('*'::_) => JsProof.Test262.Runtime.Lex.read false line c cs
  | '/',_ => some (.symbol (.word "/"),cs)
  | _,_ => JsProof.Test262.Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev plain := FunctionCallVectors.plain
def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "functionApplyVectors" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def openingLoop (ts : Tokens) : Option (List V × V × V × V × Tokens) := do
  let (vs,t) ← FunctionCallVectors.loop "nonfuns" (← opening ts)
  let t ← take [.word "Function",.dot,.word "prototype",.dot,.word "apply",.dot,.word "apply",.lp,
    .word "nonfuns",.lb,.word "i",.rb,.comma,.lb] t
  let (a,t) ← primitive t
  let (b,t) ← primitive (← take [.comma] t)
  let (c,t) ← primitive (← take [.comma] t)
  return (vs.map (fun v => match v with | .object _ => selfId | _ => v),
    a,b,c,← catchLoop (← take [.rb] t))

def countBody (strict : Bool) (t : Tokens) : Option (Nat × Tokens) := do
  let name := if strict then "strictFunLength" else "funLength"
  let (n,t) ← count (← startFunction name strict t)
  return (n,← take [.rc] (← FunctionCallVectors.identity "currentThis" t))

def receiverValue : Tokens → Option (V × Tokens)
  | ⟨.word "global",_⟩::t => some (FunctionCallVectors.top,t)
  | ⟨.word "thisObj",_⟩::t => some (FunctionCallVectors.ordinary,t)
  | t => primitive t

def nullish : Tokens → Option (V × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.primitive .null,t)
  | _ => none

def positional (t : Tokens) : Option (V × V × Tokens) := do
  if let some t := take [.rp,.semi] t then return (.undef,.undef,t)
  let (arg,t) ← receiverValue t
  if let some t := take [.rp,.semi] t then return (arg,.undef,t)
  let (array,t) ← nullish (← take [.comma] t)
  return (arg,array,← take [.rp,.semi] t)

end JsProof.Test262.FunctionApplyVectors
