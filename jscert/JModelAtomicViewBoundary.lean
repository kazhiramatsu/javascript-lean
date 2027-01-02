import JModelAtomicViewCache

/-!
The boundary probe checks the clear value, truncates the stored
integer to the lane width and tests the operation's returned value.
The reply supplies an executable witness for all boundary iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicViewBoundary
open Test262 Test262.AtomicViews
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.DataViews (residue)
open AtomicCell (transfer integer expected Reply)
open Flow.Linear (Code machine fetch insist)
open AsyncWaitInput (fetch_iff guard_iff)
open GeneratorMeta (unpack repack)
variable {e : Element} {b : Boundary} {reply : Reply}

def probe (b : Boundary) (e : Element) : Code Unit Reply :=
  insist (decide (integer (format e) b.clear = some 0)) <|
    fetch (integer (format e) b.stored) fun n =>
      fetch (transfer (format e) (residue (format e).width n) b.op) fun r =>
        insist (expected (format e) r.result b.expected) (.done r)

theorem guard_some {P : Prop} [Decidable P] {u : Unit} :
    guard P = some u ↔ P := by
  cases u
  unfold guard
  split
  · rename_i yes; exact ⟨fun _ => yes,fun _ => rfl⟩
  · rename_i no
    constructor
    · intro bad; cases bad
    · exact fun h => (no h).elim

theorem probe_iff : Flow.Runs machine (probe b e) () reply () ↔ b.probe e = some reply := by
  rw [probe,guard_iff,decide_eq_true_eq,fetch_iff,Boundary.probe]
  constructor
  · rintro ⟨clear,n,stored,more⟩
    obtain ⟨r,called,last⟩ := fetch_iff.mp more
    obtain ⟨check,done⟩ := guard_iff.mp last
    obtain ⟨rfl,_⟩ := Flow.Runs.done_iff.mp done
    exact repack (x := ()) (guard_some.mpr clear) (repack stored (repack called
      (repack (x := ()) (guard_some.mpr check) rfl)))
  · intro h
    obtain ⟨_,clear,rest⟩ := unpack h
    obtain ⟨n,stored,next⟩ := unpack rest
    obtain ⟨r,called,tail⟩ := unpack next
    obtain ⟨_,check,last⟩ := unpack tail
    cases last
    exact ⟨guard_some.mp clear,n,stored,fetch_iff.mpr ⟨_,called,
      guard_iff.mpr ⟨guard_some.mp check,.done⟩⟩⟩

theorem checked (ran : Flow.Runs machine (probe b e) () reply ()) : Verified b e reply :=
  verified (probe_iff.mp ran)

end JsProof.JSCert.Registered.AtomicViewBoundary
