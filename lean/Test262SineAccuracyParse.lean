import Test262SineAccuracyOutcome

/-!
The decimal increment and the >= comparator have dedicated tokens. The messages in the throw path cannot determine which inequality the Script actually tests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineAccuracy
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take)
open FunctionNew.Read (Reader guardEnd)
open GeneratorMeta (unpack repack)
open SineClosure (divide)

def increment := Lexeme.word "0.0001"
def greaterEqual := Lexeme.word ">="

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '0', '.'::'0'::'0'::'0'::'1'::cs => some (.symbol increment,cs)
  | '>', '='::cs => some (.symbol greaterEqual,cs)
  | c,cs => SineClosure.piece line c cs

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
  | some ts => .ok ts
  | none => JsProof.reject "sine-accuracy" "unsupported threshold token"

def sample (ts : Tokens) : Option Tokens :=
  take [.word "derivative",.lp,.word "Math",.dot,.word "sin",.comma,increment,.rp,.lp] ts

def threshold := [greaterEqual,.number 1,divide,.tenths 65536 0]

def script (ts : Tokens) : Option Tokens := do
  let ts ← SineClosure.Read.factory ts
  let ts ← take [.word "if",.lp,.word "Math",.dot,.word "abs",.lp] ts
  let ts ← take [.number 0,.rp,.minus] (← sample ts)
  let ts ← take ([.number 2,.star,.word "Math",.dot,.word "PI",.rp,.rp] ++ threshold)
    (← sample ts)
  guardEnd [] ts

def matchesScript (ts : Tokens) : Bool :=
  match script ts with
  | some [] => true
  | _ => false

theorem matches_iff (ts : Tokens) : matchesScript ts = true ↔ script ts = some [] := by
  unfold matchesScript
  cases script ts with
  | none => exact ⟨nofun,nofun⟩
  | some xs =>
    cases xs with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons => exact ⟨nofun,nofun⟩

end JsProof.Test262.SineAccuracy
