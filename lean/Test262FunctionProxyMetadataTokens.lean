import Test262FunctionProxyMetadataTheory
import Test262SmGeneratorSyntaxChunks

/-! Equality and rest tokens have to be contiguous. All supported literals are unescaped. The scanner preserves line terminators in comments for ASI and return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.','.'::'.'::t => some (.symbol (.word "..."),t)
  | '=','='::t => some (.symbol (.word "=="),t)
  | _,_ => Runtime.Lex.read false line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩

def plain (s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)

def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "proxyMetadata" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def asi : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨.word "var",true⟩::t => some (⟨.word "var",true⟩::t)
  | _ => none

def assertion := [Lexeme.word "assert",.dot,.word "sameValue",.lp]

end JsProof.Test262.FunctionProxyMetadata
