import Test262FunctionNameForMetadata

/-! Dedicated template tokens have an out-of-alphabet marker. Raw ASCII permits LF and tab only as whitespace controls. No escapes or comments are admitted inside evaluated text. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

def marker := 65536

def readTemplate : Input → Option (Text × Input)
  | [] => none
  | '`'::t => some ([],t)
  | c::t => do
    guard (c = '\n' ∨ c = '\t' ∨ (32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ '\\' ∧ c ≠ '/'))
    let (s,u) ← readTemplate t
    return (c.toNat::s,u)

def piece (line : Bool) (c : Char) (cs : Input) :
    Option (JsProof.Test262.Runtime.Lex.Part × Input) :=
  match c with
  | '?' => some (.symbol (.word "?"),cs)
  | '`' => do
    let (raw,t) ← readTemplate cs
    return (.symbol (.str (marker::raw)),t)
  | _ => JsProof.Test262.Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)
def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "functionNameFor" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def string : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::t => if s.all (fun u => decide (u < 128)) then some (s,t) else none
  | _ => none

def tagged : Tokens → Option (Text × Tokens)
  | ⟨.str (65536::s),_⟩::t => some (s,t)
  | _ => none

end JsProof.Test262.FunctionNameFor
