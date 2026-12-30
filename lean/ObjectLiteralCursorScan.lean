import ObjectLiteralCursorRun

/-! The replace collector resets the cursor before matching and again
after the final miss. Its results agree with the frame where writes to
slot zero are hidden. This keeps the stored-array lemmas applicable. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralCursor
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open RegExpCore (Code Executed Hit last)
open LiteralReplace (entry resume code Visits Stored)
open RegExpExec (lastKey)
open Outcome (Follows)
open Replacement (positions applyText)
open RegExpReplace (Scanned Rendered render Finished unboxed)

def budget (s : Text) := s.length + 2

variable {S : Type} {q s template text : Text} {id : Nat} {extra : S}
  {h : Heap S} {ids : List ObjectId}

theorem scanned (ok : Text.Valid s) (room : s.length < ArraySearch.limit)
    (valid : Text.Representable q) (start : Nat) (xs : List Object) (extra : S) :
    ∃ ys ids, Stored 3 s (heap 0 xs extra) (LiteralReplace.trace s q) ids (heap 0 ys extra) ∧
      Scanned (route q) (request s) (budget s) (heap start xs extra)
        (.normal ids,heap 0 ys extra) := by
  have enough : (positions .all s q).length < budget s :=
    Nat.succ_le_succ (LiteralCallback.count ⟨ok,Nat.le_refl _⟩ q)
  obtain ⟨ys,ids,final,store,loop⟩ := steps room valid (Replacement.correct .all s q)
    (Nat.zero_le _) enough xs extra []
  refine ⟨ys,ids,store,?_⟩
  rw [Scanned,ite_eq_left (show (request s).global = true from rfl)]
  have reset : RegExpQuery.Written (route q) (heap start xs extra) 0 RegExpQuery.zero
      (.normal (),heap 0 xs extra) :=
    Follows.normal (set_last (arr := 3) (stop := 0) (enabled (S := S) q)) rfl
  exact Follows.normal reset ⟨_,_,loop,rfl⟩

theorem finished {ops : RegExpExec.Ops S}
    (done : Rendered ops unboxed 0 (.template template) s ids {} h (.normal text,h)) :
    Finished (render ops unboxed 0) (.template template) s ids h
      (.normal (.primitive (.text text)),h) := by
  cases ids with
  | nil =>
    have eq := Completion.normal.inj (Prod.mk.inj done).1
    rw [← eq]
    rfl
  | cons i rest => exact .normal (RegExpReplace.render_iff.mpr done) rfl

def api (q : Text) : RegExpMatches.Ops S := ⟨route q,4,3,budget⟩

theorem gather (ok : Text.Valid s) (room : s.length < ArraySearch.limit)
    (valid : Text.Representable q) (start : Nat) (xs : List Object) (extra : S)
    (template : Text) :
    ∃ ys ids, Stored 3 s (heap 0 xs extra) (LiteralReplace.trace s q) ids (heap 0 ys extra) ∧
      RegExpReplace.Gathered (api q) (render (route q) unboxed 0)
        0 s (.template template) [103] (heap start xs extra)
        (.normal (.primitive (.text (applyText .all s q template))),heap 0 ys extra) := by
  obtain ⟨ys,ids,made,scan⟩ := scanned ok room valid start xs extra
  refine ⟨ys,ids,made,Follows.normal scan (finished ?_)⟩
  exact LiteralReplace.rendered (enabled (S := S) q) room valid (Replacement.correct .all s q)
    made.present (Nat.zero_le _)

end JsProof.Objects.LiteralCursor
