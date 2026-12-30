import ObjectLiteralCursorScan

/-! End-to-end @@replace for the pristine global literal matcher.
An arbitrary initial natural cursor is reset. The same receiver can be
reused, preserving all previous result arrays and external state. -/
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
open Replacement (applyText)
open RegExpReplace (unboxed render)
open LiteralCallback (Body Fits Agreed)

def performed (q : Text) (h : Heap S) (s template : Text) :=
  RegExpReplace.Executed (api q) (render (route q) unboxed 0) h (.object 0)
    (.primitive (.text s)) (.primitive (.text template))

variable {S : Type} {s q template : Text} {n : Nat} {b : Body}

theorem string (ops : Strings.Ops S) (h : Heap S) (valid : Text.Representable s) :
    Strings.Coerced ops h (.primitive (.text s)) .string ops.codec.asText (.normal s,h) := by
  apply Strings.coerce_iff.mp
  change ((if allowed s then some (Completion.normal s) else none).map
    fun x => (x,h)) = some (.normal s,h)
  rw [ite_eq_left (allowed_iff.mpr valid)]
  rfl

theorem replace (ok : Text.Valid s) (room : s.length < ArraySearch.limit)
    (valid : Text.Representable q) (well : Text.Representable template)
    (start : Nat) (xs : List Object) (extra : S) :
    ∃ ys ids, Stored 3 s (heap 0 xs extra) (LiteralReplace.trace s q) ids (heap 0 ys extra) ∧
      performed q (heap start xs extra) s template
        (.normal (.primitive (.text (applyText .all s q template))),heap 0 ys extra) := by
  obtain ⟨ys,ids,made,done⟩ := gather ok room valid start xs extra template
  have prep : RegExpReplace.Prepared (api q) (heap start xs extra) (.primitive (.text template))
      (.normal (.template template),heap start xs extra) := by
    rw [RegExpReplace.Prepared,ite_eq_right (show ¬RegExpReplace.callable (api q)
      (heap start xs extra) (.primitive (.text template)) = true from Bool.noConfusion)]
    exact Follows.normal (string _ _ well) rfl
  have flags : Text.Representable [103] := ⟨Text.valid_singleton.mpr (by decide),by decide⟩
  exact ⟨ys,ids,made,Follows.normal (string _ _ ⟨ok,Nat.le_of_lt room⟩)
    (Follows.normal prep (Follows.normal accessed (Follows.normal (string _ _ flags) done)))⟩

theorem reusable (src : Fits n s) (pat : Fits n q) (body : b.Fits n)
    (room : n < ArraySearch.limit) (fit : n+n ≤ ArraySearch.limit)
    (enough : LiteralCallback.cost n (n+1) ≤ ArraySearch.limit)
    (start id : Nat) (xs : List Object) (extra : S) :
    ∃ out ys ids,
      Agreed (route q) unboxed 0 3 id (heap 0 xs extra) s q b out ∧
      Stored 3 s (heap 0 xs extra) (LiteralReplace.trace s q) ids (heap 0 ys extra) ∧
      performed q (heap start xs extra) s b.template
        (.normal (.primitive (.text out)),heap 0 ys extra) := by
  have same := LiteralCallback.agree (box := unboxed) (budget := 0) (proto := 3)
    (id := id) (h := heap 0 xs extra) (enabled q) src pat body room fit enough
  obtain ⟨ys,ids,stored,done⟩ := replace src.1 (Nat.lt_of_le_of_lt src.2 room)
    same.search same.template start xs extra
  exact ⟨_,ys,ids,same,stored,done⟩

end JsProof.Objects.LiteralCursor
