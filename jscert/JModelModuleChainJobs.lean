import JModelModuleStep
import Test262ModuleChainJobs

/-!
Independent requests allocate distinct pending promises. Delivery can
repeat an index. At every covered endpoint that index names a settled
promise, with no queued reaction or unhandled rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImportRequests
open Test262 Test262.ModuleChain.Jobs
open Test262.ModuleImportReaction (space)
open Flow (Plan System Runs)
open ModuleStep (Models changeState)

variable {W Q R : Type} {sys : System (Queue × W) Q R}
  {q t : Queue} {s u : W} {n : Nat} {ids : List Nat}

def reserve : Nat → Plan (Queue × W) Q R Unit
  | 0 => .done ()
  | n+1 => (reserve n).bind fun _ => changeState fun q => some q.alloc

theorem reserve_iff :
    Runs sys (reserve n) ({},s) () (q,u) ↔ issue n = q ∧ s = u := by
  induction n generalizing q u with
  | zero =>
    rw [reserve,Runs.done_iff]
    constructor
    · rintro ⟨_,same⟩; cases same; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [reserve,Runs.bind_iff,issue]
    constructor
    · rintro ⟨_,⟨before,z⟩,start,next⟩
      obtain ⟨rfl,rfl⟩ := ih.mp start
      obtain ⟨eq,same⟩ := ModuleStep.step.mp next
      exact ⟨Option.some.inj eq,same⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨(),(issue n,s),ih.mpr ⟨rfl,rfl⟩,ModuleStep.step.mpr ⟨rfl,rfl⟩⟩

def send (i : Nat) : Plan (Queue × W) Q R Unit :=
  changeState fun q => q.settle i space

theorem delivery_iff :
    Runs sys (ModuleStep.walk send ids) (q,s) () (t,u) ↔ deliver q ids = some t ∧ s = u := by
  have same : ids.foldlM (fun (a : Queue) i => a.settle i space) q = deliver q ids := by
    induction ids generalizing q with
    | nil => rfl
    | cons i ids ih =>
      rw [deliver,List.foldlM_cons]
      cases h : q.settle i space with
      | none => rfl
      | some q => exact ih
  rw [←same]
  exact ModuleStep.walk_iff (one := send) (update := fun i a => a.settle i space)
    (fun i => ModuleStep.step (f := fun a : Queue => a.settle i space)) ids

def Resolved (sys : System (Queue × W) Q R) (w : W) (n : Nat) : Prop :=
  ∀ ids : List Nat, (∀ i ∈ ids, i < n) → (∀ i, i < n → i ∈ ids) →
    ∃ q t, Runs sys (reserve n) ({},w) () (q,w) ∧
      (∀ i, i < n → pending q i) ∧
      Runs sys (ModuleStep.walk send ids) (q,w) () (t,w) ∧
      t.fresh = n ∧ t.queue = [] ∧ t.unhandled = [] ∧ ∀ i, i < n → sent t i

theorem resolved_iff : Resolved sys s n ↔ AllOrders n := by
  constructor
  · intro h order within all
    obtain ⟨q,t,first,_,rest,count,idle,handled,done⟩ := h order within all
    obtain ⟨rfl,_⟩ := reserve_iff.mp first
    exact ⟨t,(delivery_iff.mp rest).1,⟨count,fun i ok => .inr (done i ok),idle,handled⟩,done⟩
  · intro h order within all
    obtain ⟨t,steps,valid,done⟩ := h order within all
    exact ⟨issue n,t,reserve_iff.mpr ⟨rfl,rfl⟩,(created n).2.2.2,
      delivery_iff.mpr ⟨steps,rfl⟩,valid.count,valid.idle,valid.handled,done⟩

end JsProof.JSCert.Registered.ImportRequests
