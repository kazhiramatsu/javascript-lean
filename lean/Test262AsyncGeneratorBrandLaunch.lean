import Test262AsyncGeneratorBrandBatch

/-!
For an arbitrary prior task store, a method call settles the fresh request immediately. Registering then allocates the child, restores handled status and places the rejection job after all pre-existing jobs. These are equations for the shared Async.State implementation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
open AsyncEdge (issue)

def already (s : Tasks) (i : Nat) :=
  s.alloc.notify (request i) [] (fault i)

def listened (s : Tasks) (i : Nat) (x : Target) :=
  let t := (already s i).alloc
  {t with queue := t.queue ++ [probe i x],unhandled := t.unhandled.erase (request i)}

theorem launch_step (s : Tasks) (i : Nat) (x : Target) (ops : Ops)
    (fresh : s.fresh = request i) :
    issue s (rejection i x ++ ops) = issue (listened s i x) ops := by
  have pending : s.alloc.lookup (request i) = some (.pending []) :=
    fresh ▸ s.allocated
  have freshReq : request i < (already s i).fresh := by
    change request i < s.fresh+1
    rw [fresh]
    exact Nat.lt_succ_self _
  have known : (already s i).alloc.lookup (request i) = some (.settled (fault i)) := by
    rw [Async.State.alloc_preserves _ _ freshReq]
    exact s.alloc.put_here _ _
  change (s.alloc.settle (request i) (fault i) >>= fun w =>
    issue w (.alloc :: .on (request i) (.inspect i x) :: ops)) = _
  rw [Async.State.settle_pending pending (fault i) rfl]
  change ((already s i).alloc.subscribe (request i) (.inspect i x) >>= fun t =>
    issue t ops) = _
  rw [Async.State.subscribe_settled known]
  rfl

theorem consecutive (i : Nat) : request (i+1) = request i+2 := by
  unfold request
  rw [Nat.succ_add]
  rfl

theorem next_free {s : Tasks} {i : Nat} (x : Target) (fresh : s.fresh = request i) :
    (listened s i x).fresh = request (i+1) := by
  change s.fresh+2 = _
  rw [fresh,consecutive]

theorem first_later (s : Tasks) (i : Nat) (x : Target) (fresh : s.fresh = request i) :
    request i < (listened s i x).fresh ∧
    (listened s i x).lookup (request i) = some (.settled (fault i)) ∧
    (listened s i x).queue = s.queue ++ [probe i x] := by
  have held : request i < (already s i).fresh := by
    change request i < s.fresh+1
    rw [fresh]
    exact Nat.lt_succ_self _
  refine ⟨Nat.lt_succ_of_lt held,?_,?_⟩
  · change (already s i).alloc.lookup (request i) = _
    rw [Async.State.alloc_preserves _ _ held]
    exact s.alloc.put_here _ _
  · change s.queue ++ [] ++ [probe i x] = _
    rw [List.append_nil]

end JsProof.Test262.AsyncGeneratorBrand
