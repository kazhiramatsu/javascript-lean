import ObjectIteratorProposalScan

/-! Observable branch laws of the unbounded scan. In particular,
a failure terminates at the failing heap, and a successful match
has a separate IteratorClose continuation that can itself fail. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Proposal
open Assignment.Closing (Hooks Closed)
variable {S : Type} {ops : Hooks S} {r : Record} {n k : Nat} {c : Cursor}
    {h t : Heap S} {out : Outcome S Notice} {e x v : Value}

theorem more_fuel (ok : scan ops r n c h = some out) :
    scan ops r (n+k) c h = some out := by
  induction n generalizing c h with
  | zero => cases ok
  | succ n ih =>
    rw [scan] at ok
    obtain ⟨⟨move,u⟩,first,last⟩ := Assign.bind_some_iff.mp ok
    rw [Nat.succ_add,scan,first]
    dsimp only [Bind.bind,Option.bind]
    dsimp only at last
    cases next : respond c move with
    | more =>
      rw [next] at last
      exact ih last
    | stop | closeMatch =>
      rw [next] at last
      exact last

theorem failed_step {atStep why} (stepAt : Moved ops true r h (.failed atStep why,t)) :
    Visits ops r c h (why.completion.map (fun _ => .endOfInput),t) := by
  cases why <;> exact .stopped stepAt rfl

theorem exhausted_search {skip} (done : Moved ops true r h (.exhausted,t)) :
    Visits ops r (.finding x skip) h (.normal .endOfInput,t) := .stopped done rfl

theorem matched_close
    (move : Moved ops true r h (.item v,t))
    (hit : ArraySearch.equal .includes v x = true)
    (close : Closed ops t r.iterator (.normal .found) out) :
    Visits ops r (.finding x (.finite 0)) h out :=
  .matched move (by rw [respond,receive,hit]; rfl) close

theorem skipped (move : Moved ops true r h (.item v,t))
    (tail : Visits ops r (.finding x (.finite n)) t out) :
    Visits ops r (.finding x (.finite (n+1))) h out := .continued move rfl tail

theorem skipping_all (move : Moved ops true r h (.item v,t))
    (tail : Visits ops r (.finding x .unbounded) t out) :
    Visits ops r (.finding x .unbounded) h out := .continued move rfl tail

theorem missed (move : Moved ops true r h (.item v,t))
    (different : ArraySearch.equal .includes v x = false)
    (tail : Visits ops r (.finding x (.finite 0)) t out) :
    Visits ops r (.finding x (.finite 0)) h out :=
  .continued move (by rw [respond,receive,different]; rfl) tail

theorem no_trailing_window (x : Value) (xs : List Value) (short : Bool)
    (full : (x::xs).length = n) :
    atEnd (.grouping (.sliding short) n (x::xs)) = .endOfInput := by
  rw [atEnd,full]
  cases short with
  | false => rfl
  | true => simp only [Bool.true_and,decide_eq_false (Nat.lt_irrefl _),Bool.false_eq_true,
      ite_false]

theorem partial_window (x : Value) (xs : List Value)
    (below : (x::xs).length < n) :
    atEnd (.grouping (.sliding true) n (x::xs)) = .yieldArray (x::xs) none := by
  rw [atEnd,decide_eq_true below]
  rfl

theorem full_window (short : Bool) (x v : Value) (xs : List Value)
    (full : (x::xs).length = n) :
    receive v (.grouping (.sliding short) n (x::xs)) =
      .stop (.normal (.yieldArray (xs ++ [v]) (some (.grouping (.sliding short) n (xs ++ [v]))))) := by
  have length : (xs ++ [v]).length = n := by
    rw [List.length_append,List.length_singleton]; exact full
  have updated : insert (.sliding short) n (x::xs) v = xs ++ [v] := by
    rw [insert,ite_eq_left full]
    rfl
  rw [receive,collect]
  dsimp only
  rw [updated,ite_eq_left length]

theorem full_chunk (v : Value) (xs : List Value)
    (full : (xs ++ [v]).length = n) :
    receive v (.grouping .disjoint n xs) =
      .stop (.normal (.yieldArray (xs ++ [v]) (some (.grouping .disjoint n [])))) := by
  rw [receive,collect]
  dsimp only [insert]
  rw [ite_eq_left full]

end JsProof.Objects.Iteration.Proposal
