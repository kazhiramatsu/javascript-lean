import Test262TemporalBoundary
import Test262IteratorFragments

/-!
The fragment reader can stop at a newline. With no ASI or restricted
productions, a complete token cannot continue across a cut. All
semicolons are mandatory. Each part must lex successfully on its own,
so an unfinished string, template or block comment cannot escape it.
The parser consumes the concatenated token stream exactly once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

namespace Fragments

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

structure CheckedRows (pr : Program) (ds : List (String × Amount)) : Prop where
  rows : ds.all (fun d => checkRow pr d.2)

theorem nil (pr : Program) : CheckedRows pr [] := ⟨rfl⟩

theorem cons (pr : Program) (d : String × Amount) (ds : List (String × Amount))
    (check : checkRow pr d.2) (tail : CheckedRows pr ds) : CheckedRows pr (d::ds) := by
  constructor
  rw [List.all_cons]
  exact Bool.and_eq_true_iff.mpr ⟨check,tail.rows⟩

theorem complete (pr : Program) (shapeOk : shape pr) (durations : checkDurations pr)
    (dates : checkDates pr) (rows : CheckedRows pr pr.durations) : ready pr := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨shapeOk,durations⟩,dates⟩,rows.rows⟩

structure Certificate (body : String) where
  snapshot : Snapshot body
  accepted : ready snapshot.program

def Pass (mode : Bool) (effective : String) :=
  ∃ header body tokens pr, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true tokens body ∧ assemble tokens = some pr ∧ Verified mode pr

theorem pass {src header body : String} (cert : Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,_,_,congrArg (script strict) bind,comment,cert.snapshot.tree.source,
    cert.snapshot.parsed,verified cert.accepted strict⟩

end Fragments

end JsProof.Test262.TemporalBoundary
