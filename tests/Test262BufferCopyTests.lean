import Test262BufferCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferCopy.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers


open JsProof.Objects.Buffers.Lock JsProof.Objects.Buffers.Move
open JsProof.Test262.Runtime (Lexeme Tokens)

def short : Program := ⟨2,none⟩
def long : Program := ⟨2,some [3,6]⟩
def spell : Lexeme → String
  | .word s => s
  | .number n => toString n
  | .str s => "'" ++ String.ofList (s.map Char.ofNat) ++ "'"
  | .lp => "(" | .rp => ")" | .lb => "[" | .rb => "]" | .lc => "{" | .rc => "}"
  | .dot => "." | .colon => ":" | .semi => ";" | .comma => ","
  | .eq => "=" | .same => "===" | .plus => "+" | .minus => "-" | .both => "&&"
  | .star => "*" | .increment => "++" | .bang => "!"
  | _ => "@"

def printed (p : Program) := String.intercalate " " ((Read.terms p).map spell)

def decoded (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def tokenized (p : Program) : Tokens :=
  (Read.terms p).map (fun x => ⟨x,false⟩)

example : parse (tokenized short) = some short := by kernel_rfl
example : parse (tokenized long) = some long := by kernel_rfl
#guard decoded (printed short) = some short
#guard decoded (printed long) = some long
#guard (decoded ((printed short).replace "<=" "< =")).isNone
#guard (decoded ((printed short).replace " / 2" " * 2")).isNone
#guard (decoded ((printed short).replace "i ++" "i\n++")).isNone
#guard (decoded ((printed long).replace "return new" "return\nnew")).isNone
#guard (decoded ((printed long).replace " / 2" " /= 2")).isNone
#guard (decoded ((printed long).replace "dest . immutable" "source . immutable")).isNone
#guard (decoded ((printed short).replace "k + 1" "k + 2")).isNone
#guard (decoded ((printed short).replace "slice" "subarray")).isNone
#guard (decoded ((printed long).replace "byteLength * 2" "byteLength * 3")).isNone
#guard (decoded ((printed short).replace "undefined" "null")).isNone
#guard (decoded ((printed long) ++ ";")).isNone
example : check short = true := by kernel_rfl
example : check long = true := by kernel_rfl
example : check ⟨0,none⟩ = true := by kernel_rfl
example : check ⟨2,some []⟩ = false := by kernel_rfl
example : check ⟨3,none⟩ = false := by kernel_rfl
example : check ⟨256,none⟩ = false := by kernel_rfl
example : check ⟨2,some [2]⟩ = false := by kernel_rfl
example : check ⟨4,some [6,1,10]⟩ = false := by kernel_rfl
example : check ⟨2,some [2^53]⟩ = false := by kernel_rfl
example : short.inputs = [none,some 0,some 1,some 2] := by kernel_rfl
example : short.schedule.length = 16 := by kernel_rfl
example : long.schedule = [⟨.fixed,some 3⟩,⟨.fixed,some 6⟩,
    ⟨.resizable,some 3⟩,⟨.resizable,some 6⟩,
    ⟨.shrunk,some 3⟩,⟨.shrunk,some 6⟩,
    ⟨.grown,some 3⟩,⟨.grown,some 6⟩] := by kernel_rfl
example : transfer .immutable (receiver 2 (some 2)) (requested (some 6)) () =
    some (frozen (some 2) 6,()) := by kernel_rfl
example : transfer .immutable (receiver 2 (some 4)) (requested none) () =
    some (frozen (some 4) 2,()) := by kernel_rfl
example : transfer .immutable (receiver 2 (some 4)) (requested (some 0)) () =
    some (frozen (some 4) 0,()) := by kernel_rfl
example : transfer .immutable (receiver 2 (some 2)) (requested (some (2^53))) () =
    some (⟨receiver 2 (some 2),.error .range⟩,()) := by kernel_rfl
example : patternAt 0 4 = [1,2,3,4] := by kernel_rfl
example : ∀ le, ∃ h t u a b, Cell true 2 .grown (some 6) le h t u a b :=
  fun le => complete .grown le ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
example : ∀ le, ∃ h t u a b, Cell false 2 .shrunk none le h t u a b :=
  fun le => complete .shrunk le ⟨by decide,by decide⟩ ⟨by decide,by decide⟩


end JsProof.Test262.BufferCopy.Tests

#print axioms JsProof.Objects.Buffers.Lock.requested
#print axioms JsProof.Objects.Buffers.Lock.requested_ok
#print axioms JsProof.Objects.Buffers.Lock.receiver
#print axioms JsProof.Objects.Buffers.Lock.frozen
#print axioms JsProof.Objects.Buffers.Lock.freeze_commit
#print axioms JsProof.Objects.Buffers.Lock.freeze_length
#print axioms JsProof.Objects.Buffers.Lock.freeze_observations
#print axioms JsProof.Objects.Buffers.Lock.freeze_at
#print axioms JsProof.Test262.BufferCopy.Maker
#print axioms JsProof.Test262.BufferCopy.Maker.name
#print axioms JsProof.Test262.BufferCopy.Maker.limit
#print axioms JsProof.Test262.BufferCopy.Sized
#print axioms JsProof.Test262.BufferCopy.Maker.initial
#print axioms JsProof.Test262.BufferCopy.Made
#print axioms JsProof.Test262.BufferCopy.allocate
#print axioms JsProof.Test262.BufferCopy.Maker.ready
#print axioms JsProof.Test262.BufferCopy.Made.blank
#print axioms JsProof.Test262.BufferCopy.Maker.geometry
#print axioms JsProof.Test262.BufferCopy.patternAt
#print axioms JsProof.Test262.BufferCopy.pattern_length
#print axioms JsProof.Test262.BufferCopy.pattern_entry
#print axioms JsProof.Test262.BufferCopy.paint_complete
#print axioms JsProof.Test262.BufferCopy.painted_byte
#print axioms JsProof.Test262.BufferCopy.Snapshot
#print axioms JsProof.Test262.BufferCopy.oracle
#print axioms JsProof.Test262.BufferCopy.preserved
#print axioms JsProof.Test262.BufferCopy.Snapshot.agrees
#print axioms JsProof.Test262.BufferCopy.Lengths
#print axioms JsProof.Test262.BufferCopy.Cell
#print axioms JsProof.Test262.BufferCopy.Verified
#print axioms JsProof.Test262.BufferCopy.complete
#print axioms JsProof.Test262.BufferCopy.Cell.verifies
#print axioms JsProof.Test262.BufferCopy.Program
#print axioms JsProof.Test262.BufferCopy.Row
#print axioms JsProof.Test262.BufferCopy.Program.inputs
#print axioms JsProof.Test262.BufferCopy.Program.block
#print axioms JsProof.Test262.BufferCopy.Program.schedule
#print axioms JsProof.Test262.BufferCopy.Program.large
#print axioms JsProof.Test262.BufferCopy.Program.sized
#print axioms JsProof.Test262.BufferCopy.eligible
#print axioms JsProof.Test262.BufferCopy.eligible_iff
#print axioms JsProof.Test262.BufferCopy.Checked
#print axioms JsProof.Test262.BufferCopy.Visits
#print axioms JsProof.Test262.BufferCopy.visits_iff
#print axioms JsProof.Test262.BufferCopy.Visits.checked
#print axioms JsProof.Test262.BufferCopy.run
#print axioms JsProof.Test262.BufferCopy.Runs
#print axioms JsProof.Test262.BufferCopy.run_iff
#print axioms JsProof.Test262.BufferCopy.Runs.count
#print axioms JsProof.Test262.BufferCopy.extra
#print axioms JsProof.Test262.BufferCopy.scan
#print axioms JsProof.Test262.BufferCopy.lex
#print axioms JsProof.Test262.BufferCopy.Scanned
#print axioms JsProof.Test262.BufferCopy.scan_sound
#print axioms JsProof.Test262.BufferCopy.scanned
#print axioms JsProof.Test262.BufferCopy.Read.Parts
#print axioms JsProof.Test262.BufferCopy.Read.v
#print axioms JsProof.Test262.BufferCopy.Read.numberList
#print axioms JsProof.Test262.BufferCopy.Read.header
#print axioms JsProof.Test262.BufferCopy.Read.length
#print axioms JsProof.Test262.BufferCopy.Read.twice
#print axioms JsProof.Test262.BufferCopy.Read.half
#print axioms JsProof.Test262.BufferCopy.Read.buffer
#print axioms JsProof.Test262.BufferCopy.Read.resize
#print axioms JsProof.Test262.BufferCopy.Read.maker
#print axioms JsProof.Test262.BufferCopy.Read.makers
#print axioms JsProof.Test262.BufferCopy.Read.loop
#print axioms JsProof.Test262.BufferCopy.Read.atIndex
#print axioms JsProof.Test262.BufferCopy.Read.outer
#print axioms JsProof.Test262.BufferCopy.Read.view
#print axioms JsProof.Test262.BufferCopy.Read.inner
#print axioms JsProof.Test262.BufferCopy.Read.writes
#print axioms JsProof.Test262.BufferCopy.Read.same
#print axioms JsProof.Test262.BufferCopy.Read.asserts
#print axioms JsProof.Test262.BufferCopy.Read.terms
#print axioms JsProof.Test262.BufferCopy.Read.lengths
#print axioms JsProof.Test262.BufferCopy.Read.hint
#print axioms JsProof.Test262.BufferCopy.parse
#print axioms JsProof.Test262.BufferCopy.parsed
#print axioms JsProof.Test262.BufferCopy.succeeds
#print axioms JsProof.Test262.BufferCopy.check
#print axioms JsProof.Test262.BufferCopy.Effects
#print axioms JsProof.Test262.BufferCopy.succeeds_iff
#print axioms JsProof.Test262.BufferCopy.check_iff
#print axioms JsProof.Test262.BufferCopy.Pass
#print axioms JsProof.Test262.BufferCopy.pass_both
#print axioms JsProof.Test262.BufferCopy.pass_sloppy
#print axioms JsProof.Test262.BufferCopy.pass_strict
#print axioms JsProof.Test262.BufferCopy.replay
#print axioms JsProof.Test262.BufferCopy.Pass.every
