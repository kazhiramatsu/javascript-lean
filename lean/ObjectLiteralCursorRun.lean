import ObjectLiteralCursorHits

/-! Lift the literal position witness to the real post-tested @@replace
collector. Each position produces a distinct array. A final miss costs
one iteration and restores lastIndex before any template expansion. -/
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
open Replacement (next)
open RegExpReplace (Step)

variable {S : Type} {s q : Text} {xs : List Object} {extra : S} {n : Nat}

theorem missed (room : s.length ≤ ArraySearch.limit)
    (miss : (code q).Selected s (.ofNat n) none) :
    RegExpExec.Requested (route q) (request s) (heap n xs extra) .active
      (.normal none,heap 0 xs extra) :=
  .active (.normal (dispatched (reset (Nat.succ_pos _) room miss)) .absent)

theorem steps {is : List Nat} {fuel : Nat}
    (room : s.length < ArraySearch.limit) (valid : Text.Representable q)
    (found : Matches s q .all n is) (small : n ≤ ArraySearch.limit)
    (enough : is.length < fuel) (xs : List Object) (extra : S) (rev : List ObjectId) :
    ∃ ys ids final,
      Stored 3 s (heap 0 xs extra) (is.map (entry s q)) ids (heap 0 ys extra) ∧
      PostTest.Within (Step (route q) (request s)) fuel ⟨heap n xs extra,rev⟩
        (.normal (rev.reverse ++ ids)) ⟨heap 0 ys extra,final⟩ := by
  induction is generalizing n fuel xs rev with
  | nil =>
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      cases found with
      | done last =>
        refine ⟨xs,[],rev,.nil,?_⟩
        rw [List.append_nil]
        exact .stop ⟨_,missed (Nat.le_of_lt room) (LiteralReplace.exhausted small last),rfl⟩
  | cons i is ih =>
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      cases found with
      | more first rest =>
        have after := LiteralReplace.within_next first.2.1 room
        have enough' := Nat.lt_of_succ_lt_succ enough
        obtain ⟨ys,ids,final,made,loop⟩ := ih rest after enough'
          (push xs s (entry s q i)) (fresh xs :: rev)
        rw [List.reverse_cons,List.append_assoc,List.singleton_append] at loop
        refine ⟨ys,fresh xs :: ids,final,.next materialized made,?_⟩
        exact .next ⟨_,observed first.2.1 valid room (LiteralReplace.selected small first),rfl⟩ loop

end JsProof.Objects.LiteralCursor
