import FlowClassStringRawScan
import ObjectStringRawPrefix

/-! Replay the complete prefix preceding a particular literal read. Each ToString result feeds the accumulated text and each updated heap feeds the next indexed lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RawSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open JoinSchedule (Methods Models measure measure_iff add)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {m : Methods S Q R} {ops : StringRaw.Ops S}

def before (m : Methods S Q R) (i k : Nat) (a : Text) : Nat → Plan (Heap S) Q R Unit
  | 0 => .done ()
  | n+1 => (piece m i k a).bind fun
    | .normal b => before m i (k+1) b n
    | _ => .blocked "the prefix stopped earlier"

theorem before_iff (ok : Models sys m ops) {i k a n h u} :
    Runs sys (before m i k a n) h () u ↔ StringRaw.Preceding ops i h k a n u := by
  induction n generalizing k a h with
  | zero =>
    constructor
    · intro run;cases run;exact .done
    intro done
    cases done
    exact .done
  | succ n ih =>
    rw [before,Runs.bind_iff]
    constructor
    · rintro ⟨out,t,first,later⟩
      cases out with
      | normal b =>
        exact .more (StringRaw.piece_iff.mp ((piece_iff ok ..).mp first)) (ih.mp later)
      | _ => cases later
    intro all
    cases all with
    | more first later =>
      exact ⟨_,_,(piece_iff ok ..).mpr (StringRaw.piece_iff.mpr first),ih.mpr later⟩

end JsProof.Flow.RawSchedule
