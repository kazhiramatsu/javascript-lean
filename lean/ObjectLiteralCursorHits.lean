import ObjectLiteralCursorRealm

/-! A successful RegExpBuiltinExec commits the matched endpoint before
allocating the result array. RegExpExec then reads element zero of that
same array and conditionally advances the updated cursor. -/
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

def fresh (xs : List Object) := (realm ++ xs).length + 1
def push (xs : List Object) (s : Text) (a : Hit) :=
  xs ++ [RegExpCore.array 3 s 0 a]

def request (s : Text) : RegExpExec.Request := ⟨0,s,true,false⟩

variable {S : Type} {extra : S} {xs : List Object} {s q : Text} {a : Hit}
  {i n : Nat}

theorem alloc :
    (heap n xs extra).allocate (RegExpCore.array 3 s 0 a) =
      (fresh xs,heap n (push xs s a) extra) := by
  unfold heap push
  rw [← List.append_assoc]
  rfl

theorem result :
    (heap n (push xs s a) extra).node (fresh xs) = some (RegExpCore.array 3 s 0 a) := by
  have good := Heap.node_allocate (heap n xs extra) (RegExpCore.array 3 s 0 a)
  rw [alloc] at good
  exact good

theorem materialized :
    RegExpCore.Materialized 3 s 0 (heap n xs extra) (some a)
      (.normal (some (fresh xs)),heap n (push xs s a) extra) := by
  have new := Heap.allocate_fresh (heap n xs extra) (RegExpCore.array 3 s 0 a)
  rw [alloc] at new
  exact .found alloc new result (RegExpCore.entries (by decide) ..)

theorem matching (room : s.length ≤ ArraySearch.limit)
    (select : (code q).Selected s (.ofNat n) (some a)) :
    Executed (engine base 3) (code q) (heap n xs extra) 0 s
      (.normal (some (fresh xs)),heap a.stop.index (push xs s a) extra) := by
  have fuel : 0 < (base (S := S)).fuel := Nat.succ_pos _
  refine ⟨supported room,Follows.normal (get_last (start := n) fuel)
    (Follows.normal (Strings.coerce_iff.mp rfl) ⟨_,select,?_⟩)⟩
  rw [RegExpCore.Committed,ite_eq_left (show (code q).stateful = true from rfl)]
  exact Follows.normal (set_last (stop := a.stop.index) (arr := 3) fuel) materialized

theorem continued (hit : At s q i) (room : s.length < ArraySearch.limit) (id : Nat) :
    RegExpExec.Advanced (route q) (request s) id q (heap (i+q.length) xs extra)
      (.normal (some id),heap (Replacement.next q i) xs extra) := by
  cases q with
  | nil =>
    apply RegExpExec.Advanced.empty rfl
    exact advance (enabled []) (Nat.le_trans (Occurrence.bounded hit) (Nat.le_of_lt room)) s id
  | cons c rest =>
    rw [Replacement.next,Nat.max_eq_right (show 1 ≤ (c::rest).length from Nat.succ_pos _)]
    exact .nonempty (by intro bad; cases bad)

theorem observed (hit : At s q i) (valid : Text.Representable q)
    (room : s.length < ArraySearch.limit)
    (select : (code q).Selected s (.ofNat n) (some (entry s q i))) :
    RegExpExec.Requested (route q) (request s) (heap n xs extra) .active
      (.normal (some (fresh xs)),heap (Replacement.next q i) (push xs s (entry s q i)) extra) := by
  apply RegExpExec.Requested.active
  apply Follows.normal (dispatched (matching (Nat.le_of_lt room) select))
  apply RegExpExec.Finished.repeated rfl
  apply Follows.normal (LiteralReplace.own_read (enabled q) result
    (RegExpCore.entries (show 0 < Arrays.maxLength by decide) 3 s (entry s q i)).full)
  exact Follows.normal (LiteralReplace.capture_read hit valid) (continued hit room _)

end JsProof.Objects.LiteralCursor
