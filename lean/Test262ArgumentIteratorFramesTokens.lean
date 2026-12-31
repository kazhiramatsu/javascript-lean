import Test262ArgumentIteratorFramesResults
import Test262SmGeneratorSyntaxChunks

/-! Only contiguous spread and unescaped, substitution-free ASCII templates are added. Backticks are kept distinct from ordinary quoted strings. Both templates are checked again against the closed indirect-eval grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)
open JsProof.Test262.Runtime (Tokens Lexeme)

def templateTail : List Char → Option (Text × List Char)
  | [] => none
  | c::cs => do
    if c.toNat = 96 then return ([],cs)
    guard (c = '\n' ∨ (32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c.toNat ≠ 36 ∧ c.toNat ≠ 92))
    let (s,t) ← templateTail cs
    return (c.toNat::s,t)

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  if c = '\n' then some (.space true,cs) else
  match c,cs with
  | '.','.'::'.'::tail => some (.symbol (.word "..."),tail)
  | _,_ =>
    if c.toNat = 96 then do
      let (s,t) ← templateTail cs
      return (.symbol (.str (65536::s)),t)
    else Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩

def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)

def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "argumentIteratorFrames" "unexpected escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def natural : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩::ts => some (n,ts)
  | _ => none

def bool : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def text : Tokens → Option (Text × Tokens)
  | ⟨.str (65536::_),_⟩::_ => none
  | ⟨.str s,_⟩::ts => some (s,ts)
  | _ => none

end JsProof.Test262.ArgumentIteratorFrames
