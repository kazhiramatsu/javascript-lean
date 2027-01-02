import FlowDynamicOptionPair
import Test262DynamicReuse

/-!
Read both completed result slots in source order. Resolve each through
the cache and, for a module client, compare both against the live binding.
The scheduler covers both publication orders with or without interleaving.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ReuseObserve
open Test262 Test262.DynamicReuse
open Flow.Linear (Code effect machine fetch)
open DynamicOption.Load
open DynamicOption.Load.Pair (Partial Report)
variable {g : Goal} {m : Cache} {root path : String} {u : Partial} {r : Report}
  {reverse together : Bool}

def check (g : Goal) (root path : String) (u : Partial) : Code Cache Bool :=
  fetch u.slots.complete fun (a,b) => .read fun m =>
    fetch (deref m path a) fun left =>
    fetch (deref m path b) fun right =>
    let same := left.same right
    match g with
    | .script => .done same
    | .imported x => fetch (binding m root x) fun v =>
      .done (same && left.same v && right.same v)

theorem check_eq :
    effect (check g root path u) m =
      (DynamicReuse.compare m root path g u).map (fun ok => (ok,m)) := by
  rw [check,Flow.Linear.lookup,DynamicReuse.compare]
  cases u.slots.complete with
  | none => rfl
  | some pair =>
    rcases pair with ⟨a,b⟩
    dsimp only [Option.bind_eq_bind,Option.bind,effect]
    rw [Flow.Linear.lookup]
    cases deref m path a with
    | none => rfl
    | some left =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.lookup]
      cases deref m path b with
      | none => rfl
      | some right =>
        cases g with
        | script => rfl
        | imported x =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [Flow.Linear.lookup]
          cases binding m root x <;> rfl

theorem check_iff : Flow.Runs machine (check g root path u) m true m ↔
    DynamicReuse.compare m root path g u = some true := by
  rw [Flow.Linear.runs_iff,check_eq]
  cases DynamicReuse.compare _ _ _ _ _ <;> simp

def Release (g : Goal) (root path : String) (m : Cache)
    (reverse together : Bool) (u : Partial) (r : Report) :=
  DynamicOptionComposition.Load.Collected reverse together true u r ∧
    Flow.Runs machine (check g root path u) m true m

theorem release_iff : Release g root path m reverse together u r ↔
    Reused g root path m reverse together u r := by
  rw [Release,DynamicOptionComposition.Load.collected_iff,check_iff]
  constructor
  · rintro ⟨⟨ready,after⟩,matched⟩
    obtain ⟨v,built,classes⟩ := Pair.scheduled reverse together
    obtain ⟨w,post,done⟩ := Pair.reported true ready
    cases Option.some.inj (built.symm.trans ready)
    cases Option.some.inj (post.symm.trans after)
    exact ⟨rfl,ready,classes,matched,after,done,done.calledOnce⟩
  · intro h; exact ⟨⟨h.order,h.notified⟩,h.asserted⟩

def AllOrders (g : Goal) (root path : String) (m : Cache) :=
  ∀ reverse together, ∃ u r, Release g root path m reverse together u r

theorem published_iff : AllOrders g root path m ↔ Published g root path m := by
  exact forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => exists_congr fun _ => release_iff

theorem result (run : Release g root path m reverse together u r) :
    u.history = [reverse,!reverse] ∧ u.slots.complete = some (.object 0,.object 0) ∧
    r.notices = [ModuleDynamic.returned] ∧ r.state.queue = [] ∧ r.state.unhandled = [] := by
  have h := release_iff.mp run
  exact ⟨h.published.order,h.published.values,h.success,h.received.empty,h.received.quiet⟩

end JsProof.JSCert.Registered.ReuseObserve
