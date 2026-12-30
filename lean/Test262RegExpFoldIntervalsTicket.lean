import Test262RegExpFoldIntervalsCheck
import Test262RegExpModifierSlices

/-! Replay proofs are cut only at semicolon and line boundaries.
The scanner sees the actual byte offset. The parser checks the
complete concatenated token stream. Group results are independent
opaque lemmas and replaying them leaves the same List.all proposition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldIntervals
open Objects
open Values (Text)
open RegExpCursor (Context create)
open RegExpUnicodeExec (invoke invoked Invoked Result inspect Observed)
open StringScripts (World)
open RegExpModifierParts (Slice Covered scanAt terminal)

structure Batch (offset : Nat) where
  slices : List Slice
  covered : Covered offset slices

def Batch.done (off : Nat) : Batch off := ⟨[],.nil⟩

def Batch.push (off width : Nat) (input : String) (ts : Lex.Tokens)
    (size : input.utf8ByteSize = width) (scanned : scanAt off width input = some ts)
    (closed : terminal ts = true) (tail : Batch (off + width)) : Batch off :=
  ⟨⟨input,off,width,ts⟩ :: tail.slices,.next rfl ⟨size,scanned,closed⟩ tail.covered⟩

structure Receipt where
  program : Program
  valid : check program = true

def Receipt.empty : Receipt := ⟨[],rfl⟩

theorem cons (ok : Group.check g = true) (rest : check gs = true) :
    check (g :: gs) = true := Bool.and_eq_true_iff.mpr ⟨ok,rest⟩

def Receipt.push (g : Group) (ok : Group.check g = true) (tail : Receipt) : Receipt :=
  ⟨g :: tail.program,cons ok tail.valid⟩

structure Snapshot where
  source : Batch 0
  result : Receipt

def Snapshot.body (s : Snapshot) := RegExpModifierParts.join (s.source.slices.map Slice.text)
def Snapshot.tokens (s : Snapshot) := RegExpModifierParts.tokens s.source.slices

end JsProof.Test262.RegExpFoldIntervals
