import Test262TemporalRelationsProgram
import Test262TemporalRelationsRead
import Test262IteratorFragments

/-!
Keep kernel reduction of long comparison tables local to each
fragment. Every cut is checked at an actual LF and each fragment is
lexed completely. Restore the line break before the next token,
including after blank lines, for automatic semicolon insertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)

def read (s : String) := (lexAll s).toOption

def continueLine : Tokens → Tokens
  | [] => []
  | t::ts => {t with line := true}::ts

def join : List Tokens → Tokens
  | [] => []
  | first::rest => first ++ (rest.map continueLine).flatten

def assemble (xs : List Tokens) := parse (join xs)

/-- Untrusted suggestions for line boundaries, replayed by the kernel. -/
def chunks (body : String) : Option (Array (String × Tokens)) := do
  let mut parts := #[]
  let mut buffer : List String := []
  let mut size := 0
  for line in body.splitOn "\n" do
    if size + line.utf8ByteSize > 290 && !buffer.isEmpty then
      let text := String.intercalate "\n" buffer.reverse
      let ts ← read text
      parts := parts.push (text,ts)
      buffer := []
      size := 0
    buffer := line :: buffer
    size := size + line.utf8ByteSize + 1
  let last := String.intercalate "\n" buffer.reverse
  return parts.push (last,← read last)

structure Snapshot (body : String) where
  tree : IteratorFragments.Chunk read true body
  program : Program
  parsed : assemble tree.items = some program


def Certified (strict : Bool) (effective : String) :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true ts body ∧ assemble ts = some p ∧ Verified strict p ∧
    ∃ n, Executed strict Initial.realm p {} (empty p.sig) n

theorem prove {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (ok : check snapshot.program = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof : Verified strict snapshot.program := verified ok strict
  exact ⟨header,body,_,_,congrArg (script strict) bind,comment,snapshot.tree.source,
    snapshot.parsed,proof,realized proof⟩

end JsProof.Test262.TemporalRelations
