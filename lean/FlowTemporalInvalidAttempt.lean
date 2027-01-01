import FlowTemporalInvalidThrow
import FlowTemporalPath
import FlowSeries

/-!
Resolve the callable afresh for each assertion. Its argument preparation
may extend the heap before the ISO exception is allocated. Both lists
of attempts and individual attempts use that same updated world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

variable {test : Attempt} {xs ys : List Attempt}

def attempt (strict : Bool) (r : TemporalInvalid.Realm) (s : Site) (i : ObjectId)
    (x : Text) (test : Attempt) : Code S Unit :=
  seq (path strict {} r.root r.fn s.target) (seq (ensure (r.calls r.fn))
    (seq (invoke r s i x test) (expectThrow r s x)))

theorem attempt_iff : Runs sys (attempt strict r s i x test) w () t ↔
    TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target ∧ r.calls r.fn = true ∧
      ∃ mid, Invoked r s i x w test mid ∧ Throws r s x mid t := by
  rw [attempt,path_step,test_step,seq_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun _ => and_congr invoke_iff expect_iff))

def trials (strict : Bool) (r : TemporalInvalid.Realm) (s : Site) (i : ObjectId)
    (x : Text) (tests : List Attempt) : Code S Unit :=
  Flow.Series.compile (attempt strict r s i x) tests

theorem trials_iff : Runs sys (trials strict r s i x xs) w () t ↔
    Assertions strict r s i x w xs t := by
  unfold trials
  induction xs generalizing w with
  | nil => exact ⟨fun ran => by cases ran; exact .done,fun ok => by cases ok; exact .done⟩
  | cons a rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,many⟩
      obtain ⟨resolved,callable,_,call,raised⟩ := attempt_iff.mp one
      exact .next resolved callable call raised (ih.mp many)
    · intro ok
      cases ok with
      | next resolved callable call raised many =>
        exact ⟨_,attempt_iff.mpr ⟨resolved,callable,_,call,raised⟩,ih.mpr many⟩

theorem trials_trace : Trace (trials strict r s i x xs) w () t ↔
    Assertions strict r s i x w xs t := trace_iff.trans trials_iff

theorem trials_append :
    Trace (trials strict r s i x (xs ++ ys)) w () t ↔
      ∃ mid, Trace (trials strict r s i x xs) w () mid ∧
        Trace (trials strict r s i x ys) mid () t := Flow.Series.trace_append

theorem trials_preserve (ok : Assertions strict r s i x w xs t) : w.extendsHeap t := by
  induction ok with
  | done => exact World.unchanged _
  | next _ _ call thrown _ ih =>
    exact World.append (invoke_preserves call) (World.append (exceptional_state thrown).2 ih)

end JsProof.Test262.TemporalInvalidComposition
