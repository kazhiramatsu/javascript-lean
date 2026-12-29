import Test262StringPatternMatch
import Test262StringPatternMarks

/-! The split certificate concludes the original check. This is a replay
strategy for short scripts with many global matches. It is independent
of parsing and does not alter the accepted Script semantics. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringPatternMatch.Cuts
open StringPatternValues
open StringPatternValues.Parts

def suggest (p : Program) : Option (List Mark) := do
  let (f,h) ← prepare p.subject p.entries
  propose StringPattern.initial f 16 (.sequence p.operations) h

def frame (p : Program) : Frame :=
  ((prepare p.subject p.entries).map Prod.fst).getD ⟨[],none,none⟩

def ready (p : Program) :=
  StringPattern.charRange p.subject && p.subject.length ≤ 192 && !p.operations.isEmpty

abbrev Piece (p : Program) (ms : List Mark) (i : Nat) :=
  Part StringPattern.initial (frame p) ms i

theorem checked {p : Program} {ms : List Mark}
    (domain : ready p = true)
    (setup : prepare p.subject p.entries = some (frame p,point StringPattern.initial ms 0))
    (start : (mark ms 0).task = .sequence p.operations)
    (x0 : Piece p ms 0) (x1 : Piece p ms 1) (x2 : Piece p ms 2)
    (x3 : Piece p ms 3) (x4 : Piece p ms 4) (x5 : Piece p ms 5)
    (x6 : Piece p ms 6) (x7 : Piece p ms 7) (x8 : Piece p ms 8)
    (x9 : Piece p ms 9) (x10 : Piece p ms 10) (x11 : Piece p ms 11)
    (x12 : Piece p ms 12) (x13 : Piece p ms 13) (x14 : Piece p ms 14)
    (x15 : Piece p ms 15)
    (stop : (mark ms 16).task = .sequence []) : check p = true := by
  have all := chain start x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 stop
  have ran : execute p = some (point StringPattern.initial ms 16) :=
    Objects.Assign.bind_some_iff.mpr ⟨(),by
      change (guard (ready p) : Option Unit) = some ()
      rw [domain];rfl,Objects.Assign.bind_some_iff.mpr ⟨_,setup,all⟩⟩
  unfold check
  rw [ran];rfl

end JsProof.Test262.StringPatternMatch.Cuts
