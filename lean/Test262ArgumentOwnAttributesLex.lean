import Test262FunctionAliasChunk
import Test262SmGeneratorSyntaxChunks

/-! A single relational token is added to the Script lexer. Backslash
escapes are excluded so the strict directive cannot be counterfeited. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes

open JsProof.Test262.Runtime (Tokens)

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  if c = '>' then
    match cs with
    | '='::tail => some (.symbol (.word ">="),tail)
    | _ => none
  else FunctionAlias.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,FunctionAlias.Chunk.newline_piece⟩

def plain(s : String) := (bytes s).all fun c => decide (c.toNat ≠ 92)

def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "argumentOwnAttributes" "unexpected escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

theorem contiguous (line : Bool) (tail : List Char) :
    piece line '>' ('='::tail) = some (.symbol (.word ">="),tail) ∧
    piece line '>' (' '::'='::tail) = none := ⟨rfl,rfl⟩

end JsProof.Test262.ArgumentOwnAttributes
