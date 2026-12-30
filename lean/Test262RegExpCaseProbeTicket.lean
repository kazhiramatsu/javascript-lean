import Test262RegExpCaseProbeScript
import Test262RegExpModifierSlices

/-! Validate each block at its physical byte offset. Only the first
block can introduce throwaway var declarations. No split may occur
before a complete semicolon-terminated assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaseProbe
open Objects
open Values (Text)
open Objects.RegExpFold (Enclosure)
open TypedArrayBrands (Tokens Reader)
open RegExpLegacyCase (Mode accepts Canonicalized)
open RegExpSimple (Edition compiled)
open RegExpCursor (initial create Context Method)
open RegExpSteps (ops)
open StringScripts (World)
open RegExpUnicodeExec (primitive)
open RegExpModifierParts (Slice Covered scanAt terminal)

def Block (s : Slice) :=
  s.Valid ∧ 0 < s.width ∧ ∃ p, readAt s.start s.tokens = some p ∧ Verified p

def hasSize (n : Nat) := decide (0 < n)

theorem block (off width : Nat) (input : String) (ts : Lex.Tokens)
    (size : input.utf8ByteSize = width) (positive : hasSize width = true)
    (scanned : scanAt off width input = some ts) (closed : terminal ts = true)
    (ok : accepted off ts = true) : Block ⟨input,off,width,ts⟩ :=
  ⟨⟨size,scanned,closed⟩,of_decide_eq_true positive,acceptedAt ok⟩

inductive All : Nat → List Slice → Prop where
  | done : All n []
  | next {s : Slice} : n = s.start → Block s → All (s.start + s.width) more → All n (s :: more)

theorem All.covered (h : All n ss) : Covered n ss := by
  induction h with
  | done => exact .nil
  | next off yes _ tail => exact .next off yes.1 tail

structure Batch (n : Nat) where
  slices : List Slice
  valid : All n slices

def Batch.done (n : Nat) : Batch n := ⟨[],.done⟩

def Batch.push (off width : Nat) (input : String) (ts : Lex.Tokens)
    (ok : Block ⟨input,off,width,ts⟩) (tail : Batch (off + width)) : Batch off :=
  ⟨⟨input,off,width,ts⟩ :: tail.slices,.next rfl ok tail.valid⟩

def Batch.body (s : Batch 0) := RegExpModifierParts.join (s.slices.map Slice.text)

end JsProof.Test262.RegExpCaseProbe
