import Test262TemporalHalfPointVerified
import Test262IteratorFragments

/-!
A lexical fragment ends at a line break outside strings, templates and
block comments. The grammar has explicit semicolons and no restricted
productions. The parser consumes the entire flattened token stream.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
open TemporalLex (Reader word string take)

def read (s : String) : Option Tokens :=
  match lexAll s with
  | .ok ts => some ts
  | .error _ => none

def assemble (xs : List Tokens) := parse xs.flatten

/-- Untrusted suggestions for line boundaries, replayed by the kernel. -/
def chunks (body : String) : Option (Array (String × Tokens)) := do
  let mut parts := #[]
  let mut buffer : List String := []
  let mut size := 0
  for line in body.splitOn "\n" do
    if size + line.utf8ByteSize > 224 && !buffer.isEmpty then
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

theorem complete (p : Program) (form : shape p) (ok : verifies p.family p.since [] p.steps) :
    check p := Bool.and_eq_true_iff.mpr ⟨form,ok⟩

structure Certificate (body : String) where
  snapshot : Snapshot body
  accepted : check snapshot.program

def Pass (mode : Bool) (effective : String) :=
  ∃ header body tokens pr, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true tokens body ∧ assemble tokens = some pr ∧ Verified mode pr

theorem pass {src header body : String} (cert : Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,_,_,congrArg (script strict) bind,comment,cert.snapshot.tree.source,
    cert.snapshot.parsed,verified cert.accepted strict⟩

end JsProof.Test262.TemporalHalfPoint
