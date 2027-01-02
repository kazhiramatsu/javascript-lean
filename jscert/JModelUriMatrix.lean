import JModelUriVisits

/-!
The outer counter ranges over leading bytes. Every inner visit builds
one attempted decoding input. All permitted message choices can run,
and every finite abstract traversal can be reproduced with the same
intermediate and final heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.UriFailure
open Objects Test262 Test262.UriReject
open Test262.ErrorFamily (World Message)
open Values (Text)
open Flow.Linear (Code machine require require_iff)
open Flow (Runs)
variable {h t u : World} {s : Text} {m : UriCodec.Mode} {msg : Message}
  {a : UriReject.Program} {i n : Nat}

abbrev Messages := Nat → Nat → Message
variable {plan : Messages} {b : Nat} {choices : Nat → Message}

def inner (a : UriReject.Program) (b j : Nat) : Message → Code World Unit :=
  attempt a.mode (a.shape.input b j)

def row (a : UriReject.Program) (b : Nat) (choices : Nat → Message) : Code World Unit :=
  walk (inner a b) choices a.shape.first a.shape.count

def matrix (a : UriReject.Program) (plan : Messages) : Code World Unit :=
  walk (row a) plan a.lo a.rows

theorem row_sound (ready : Ready h) (ran : Runs machine (row a b choices) h () t) :
    Ready t ∧ Row a b h t := by
  apply project _ ready ran
  intro j choice state next valid run
  have hit : Caught a.mode (a.shape.input b j) state next :=
    (caught_iff valid).mpr ⟨choice,run⟩
  exact ⟨hit.continues valid,hit⟩

theorem row_complete (ready : Ready h) (steps : Row a b h t) :
    Ready t ∧ ∃ choices, Runs machine (row a b choices) h () t := by
  apply realize .absent _ ready steps
  intro j state next valid hit
  exact ⟨hit.continues valid,(caught_iff valid).mp hit⟩

theorem matrix_sound (ready : Ready h) (ran : Runs machine (matrix a plan) h () t) :
    Ready t ∧ Traversed a h t :=
  project (fun _ _ {_ _} => row_sound) ready ran

theorem matrix_complete (ready : Ready h) (steps : Traversed a h t) :
    Ready t ∧ ∃ plan, Runs machine (matrix a plan) h () t :=
  realize (fun _ => .absent) (fun _ {_ _} => row_complete) ready steps

theorem matrix_total (cover : Covers a) (ready : Ready h) (plan : Messages) :
    ∃ t, Ready t ∧ Runs machine (matrix a plan) h () t := by
  refine total ?_ ready
  intro b start stop state valid
  rw [UriReject.Program.stop cover.lo] at stop
  refine total ?_ valid
  intro j left right mid stable
  have bad := cover.rejects start (Nat.le_of_lt_succ stop) left right
  exact ⟨_,stable.build (plan b j),(caught_by stable).mpr ⟨bad,rfl⟩⟩

theorem same_count {other : Messages} (ready : Ready h)
    (one : Runs machine (matrix a plan) h () t)
    (two : Runs machine (matrix a other) h () u) :
    t.heap.nodes.length = u.heap.nodes.length :=
  (matrix_sound ready one).2.count.trans (matrix_sound ready two).2.count.symm

end JsProof.JSCert.Registered.UriFailure
