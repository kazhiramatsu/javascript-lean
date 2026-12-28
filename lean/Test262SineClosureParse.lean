import Test262SineClosureGlobal

/-!
Only the exact decimal forms .0001 and 0.5 are admitted. Comments are recognized before division. Require both name probes, the returned function, both callback applications and the full wrapper, including all return operand line restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineClosure
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd)
open FunctionAlias.Read (textCheck)
open GeneratorMeta (ascii unpack repack)
open ForInGuard (ne)

def tiny := Lexeme.word ".0001"
def divide := Lexeme.word "/"

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '.', '0'::'0'::'0'::'1'::cs => some (.symbol tiny,cs)
  | '/', '/'::cs => Runtime.Lex.read false line '/' ('/'::cs)
  | '/', '*'::cs => Runtime.Lex.read false line '/' ('*'::cs)
  | '/', '='::_ => none
  | '/', cs => some (.symbol divide,cs)
  | '!', '='::'='::cs => some (.symbol ne,cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lex (src : String) : JsProof.Result Tokens :=
  let cs := bytes src
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "sine" "unsupported numeric closure token"

namespace Read

def factory (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "derivative",.lp,.word "f",.comma,
    .word "dx",.rp,.lc,.word "return"] ts
  let ts ← take [.word "function",.lp,.word "x",.rp,.lc,.word "return"] (← tight ts)
  take [.lp,.word "f",.lp,.word "x",.plus,.word "dx",.rp,.minus,
    .word "f",.lp,.word "x",.rp,.rp,divide,.word "dx",.semi,.rc,.semi,.rc] (← tight ts)

def inspect := textCheck [.word "typeof",.word "sinx"]

def script : Reader Program := fun ts => do
  let (first,ts) ← inspect ts
  let ts ← factory (← take [.word "var",.word "__val",.eq] ts)
  let ts ← take [.lp,.word "function",.word "sinx",.lp,.word "x",.rp,.lc,.word "return"] ts
  let ts ← take [.word "Math",.dot,.word "sin",.lp,.word "x",.rp,.semi,.rc,.comma,
    tiny,.rp,.lp,.tenths 0 5,.rp,.semi] (← tight ts)
  let (last,ts) ← inspect ts
  pure (⟨first,last⟩,ts)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨q,t⟩,hit,ok⟩ := unpack ok
    cases t with
    | nil => cases ok; exact hit
    | cons => cases ok
  · intro hit
    exact repack hit rfl

end JsProof.Test262.SineClosure
