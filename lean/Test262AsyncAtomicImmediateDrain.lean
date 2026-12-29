import Test262AsyncAtomicImmediateQueue

/-!
The remaining count equals the number of input reactions still outstanding.
The next head fills the next contiguous slot. Each ignored then capability
settles with undefined. Only the last element can enqueue the user callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicImmediate
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

def shift (s : Ledger) (tail : List Job) := { s with queue := tail }

def collect : Nat → Ledger → List Datum → Option (Ledger × List Datum)
  | 0,s,done => some (s,done)
  | n+1,s,done => do
    let (.slot i ignored,.fulfilled (.scalar x)) :: tail := s.queue | none
    guard (i = done.length)
    let rest := shift s tail
    let t ← if n = 0 then rest.settle 0 arrayResult else some rest
    let k ← t.settle ignored unitResult
    collect n k (done ++ [x])

structure During (s : Ledger) (next : Nat) (done xs : List Datum) : Prop where
  above : 2 < next
  fifo : s.queue = sequence done.length next xs
  first : s.lookup 0 = some (.pending [.examine])
  second : s.lookup 1 = some (.pending [.signal])
  last : s.lookup 2 = some (.pending [])
  clean : s.unhandled = []
  pending : Pending s next xs

structure Collected (s : Ledger) : Prop where
  fifo : s.queue = [(.examine,arrayResult)]
  first : s.lookup 0 = some (.settled arrayResult)
  second : s.lookup 1 = some (.pending [.signal])
  last : s.lookup 2 = some (.pending [])
  clean : s.unhandled = []

def release (s : Ledger) (id : Nat) := s.notify id [] unitResult

theorem release_queue (s : Ledger) (id : Nat) : (release s id).queue = s.queue :=
  List.append_nil _

theorem release_keeps (s : Ledger) {i j : Nat} (ne : i ≠ j) :
    (release s i).lookup j = s.lookup j :=
  s.notify_preserves _ _ _ _ ne

theorem During.later (ok : During s next done (x::xs)) :
    let tail := sequence (done.length+1) (next+2) xs
    let t := release (shift s tail) (next+1)
    During t (next+2) (done ++ [x]) xs := by
  let rest := shift s (sequence (done.length+1) (next+2) xs)
  have above : 2 < next+1 := Nat.lt_succ_of_lt ok.above
  have high : 1 < next+1 := Nat.lt_trans (by decide) above
  have low : 0 < next+1 := Nat.zero_lt_succ _
  refine ⟨Nat.lt_succ_of_lt above,?_,?_,?_,?_,ok.clean,?_⟩
  · rw [release_queue,List.length_append]; rfl
  · exact (release_keeps rest (Nat.ne_of_gt low)).trans ok.first
  · exact (release_keeps rest (Nat.ne_of_gt high)).trans ok.second
  · exact (release_keeps rest (Nat.ne_of_gt above)).trans ok.last
  · exact ok.pending.2.keeps (fun j hj =>
      release_keeps rest (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _) hj)))

theorem During.finish (ok : During s next done [x]) :
    let t := (shift s []).notify 0 [.examine] arrayResult
    Collected (release t (next+1)) := by
  let u := shift s []
  let t := u.notify 0 [.examine] arrayResult
  have above : 2 < next+1 := Nat.lt_succ_of_lt ok.above
  have high : 1 < next+1 := Nat.lt_trans (by decide) above
  have low : 0 < next+1 := Nat.zero_lt_succ _
  refine ⟨release_queue t _,?_,?_,?_,ok.clean⟩
  · exact (release_keeps t (Nat.ne_of_gt low)).trans (u.put_here _ _)
  · exact (release_keeps t (Nat.ne_of_gt high)).trans
      ((u.notify_preserves 0 1 _ _ (by decide)).trans ok.second)
  · exact (release_keeps t (Nat.ne_of_gt above)).trans
      ((u.notify_preserves 0 2 _ _ (by decide)).trans ok.last)

theorem During.collect_all (ok : During s next done (x::xs)) :
    ∃ t, collect (xs.length+1) s done = some (t,done ++ (x::xs)) ∧ Collected t := by
  induction xs generalizing next s done x with
  | nil =>
    let u := shift s []
    let t := u.notify 0 [.examine] arrayResult
    have end0 : u.lookup 0 = some (.pending [.examine]) := ok.first
    have discard : t.lookup (next+1) = some (.pending []) :=
      (u.notify_preserves 0 _ _ _ (Nat.ne_of_lt (Nat.zero_lt_succ _))).trans ok.pending.1
    refine ⟨_,?_,ok.finish⟩
    rw [collect,ok.fifo]
    change (guard (done.length = done.length) >>= fun _ =>
        u.settle 0 arrayResult >>= fun q =>
        q.settle (next+1) unitResult >>= fun k => some (k,done ++ [x])) = _
    rw [Async.State.settle_pending end0 _ rfl]
    have same : (guard (done.length = done.length) : Option Unit) = some () := by
      rw [guard,ite_eq_left rfl]; rfl
    exact repack same (repack rfl (repack (Async.State.settle_pending discard _ rfl) rfl))
  | cons y ys ih =>
    let tail := sequence (done.length+1) (next+2) (y::ys)
    let u := shift s tail
    have discard : u.lookup (next+1) = some (.pending []) := ok.pending.1
    obtain ⟨t,more,valid⟩ := ih ok.later
    refine ⟨t,?_,valid⟩
    rw [collect,ok.fifo]
    have same : (guard (done.length = done.length) : Option Unit) = some () := by
      rw [guard,ite_eq_left rfl]; rfl
    rw [List.append_assoc] at more
    exact repack same (repack (show some u = some u from rfl)
      (repack (Async.State.settle_pending discard _ rfl) more))

def aggregate (xs : List Datum) : Option (Ledger × List Datum) := do
  let s ← launch xs
  collect xs.length s []

theorem aggregate_order {xs : List Datum} (used : xs.isEmpty = false) :
    ∃ t, aggregate xs = some (t,xs) ∧ Collected t := by
  obtain ⟨s,started,ready⟩ := launch_total used
  have run : During s 3 [] xs :=
    ⟨by decide,ready.fifo,ready.first,ready.second,ready.last,ready.clean,ready.pending⟩
  cases xs with
  | nil => cases used
  | cons x xs =>
    obtain ⟨t,done,final⟩ := run.collect_all
    exact ⟨t,repack started done,final⟩

theorem aggregate_result (ok : aggregate xs = some (s,ys)) : xs = ys ∧ Collected s := by
  obtain ⟨_,start,_⟩ := unpack ok
  obtain ⟨_,ran,final⟩ := aggregate_order (launched start).inputs
  rw [ran] at ok
  cases ok
  exact ⟨rfl,final⟩

end JsProof.Test262.AsyncAtomicImmediate
