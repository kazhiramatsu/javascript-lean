import Test262AsyncGeneratorDrainWaiting

/-!
Draining settles native method promises in request order. Each
pending promise contributes exactly its registered listeners to
the job FIFO. Previously queued jobs stay ahead of all of them.
The same segment can be executed by the concrete promise machine.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (Record)
open PromiseSpec (Machine Segment Action Command Represents)
variable {K : Type}

def ids (rs : List Record) := rs.map Prod.fst

def Pending (m : Machine K) (rs : List Record) :=
  ∀ i, i ∈ ids rs → ∃ ks, m.slot i = some (.pending ks)

def observers (m : Machine K) (i : Nat) : List K :=
  match m.slot i with
  | some (.pending ks) => ks
  | _ => []

def jobs (m : Machine K) (rs : List Record) : List (Async.Job K) :=
  rs.flatMap fun (i,r) => (observers m i).map fun k => (k,r.result i)

def commands (rs : List Record) : List (Command K) :=
  rs.map fun (i,r) => .settle i (r.result i)

/-- Update a fresh request without changing the subscriptions of any
other request. The iterator result itself has no callable then. -/
def commit (m : Machine K) (i : Nat) (ks : List K) (r : Response) : Machine K :=
  {m.write i (.settled (r.result i)) with
    queue := m.queue ++ ks.map (fun k => (k,r.result i))
    tracked := fun j => (j = i ∧ (r.result i).isRejection = true ∧ ks = []) ∨ m.tracked j}

theorem unaffected {m : Machine K} {i j ks r} (ne : j ≠ i) :
    (commit m i ks r).slot j = m.slot j := by
  change (if j = i then _ else m.slot j) = _
  rw [ite_eq_right ne]

theorem Pending.tail {m : Machine K} {i ks r rs}
    (pending : Pending m ((i,r) :: rs)) (fresh : i ∉ ids rs) :
    Pending (commit m i ks r) rs := by
  intro j mem
  have ne : j ≠ i := fun eq => fresh (eq ▸ mem)
  rw [unaffected ne]
  exact pending j (.tail _ mem)

theorem unaffected_jobs {m : Machine K} {i ks r rs} (fresh : i ∉ ids rs) :
    jobs (commit m i ks r) rs = jobs m rs := by
  induction rs with
  | nil => rfl
  | cons pair rs ih =>
    obtain ⟨j,v⟩ := pair
    have ne : j ≠ i := by
      intro eq
      subst j
      exact fresh (.head _)
    have same : observers (commit m i ks r) j = observers m j := by
      rw [observers,unaffected ne]
      rfl
    have rest := ih (fun h => fresh (.tail _ h))
    unfold jobs at rest ⊢
    rw [List.flatMap_cons,List.flatMap_cons]
    dsimp only
    rw [same,rest]

theorem segment {m : Machine K} {rs} (pending : Pending m rs) (unique : (ids rs).Nodup) :
    ∃ n, Segment m (commands rs) n ∧ n.queue = m.queue ++ jobs m rs ∧ n.fresh = m.fresh := by
  induction rs generalizing m with
  | nil => exact ⟨m,.nil _,(List.append_nil _).symm,rfl⟩
  | cons pair rs ih =>
    obtain ⟨i,r⟩ := pair
    obtain ⟨ks,found⟩ := pending i (.head _)
    have first : Action m (.settle i (r.result i)) (commit m i ks r) :=
      .first found (r.supported i)
    have fresh : i ∉ ids rs := by
      cases unique with
      | cons h _ => intro mem; exact h i mem rfl
    have tail : (ids rs).Nodup := by cases unique with | cons _ h => exact h
    obtain ⟨n,seg,q,size⟩ := ih (pending.tail (ks := ks) fresh) tail
    refine ⟨n,.cons first seg,?_,size⟩
    rw [q,unaffected_jobs fresh]
    have same : observers m i = ks := by rw [observers,found]
    change (m.queue ++ ks.map (fun k => (k,r.result i))) ++ jobs m rs = _
    rw [List.append_assoc]
    unfold jobs
    rw [List.flatMap_cons]
    dsimp only
    rw [same]

end JsProof.Test262.AsyncGeneratorDrain
