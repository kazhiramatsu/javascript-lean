import FlowTlaPark
import FlowTlaDelivery

/-! Only a fulfilled iterator result whose done flag is false can
deliver an element. Rejection is propagated before body entry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

theorem unpack_eq (w : World) (r : Outcome) :
    effect (unpack r) w =
      match r with
      | .rejected _ => some (r,w)
      | .fulfilled obj =>
        (do let .iteratorResult v false ← w.atRef obj | none
            return (.fulfilled v,w)) := by
  cases r with
  | rejected => rfl
  | fulfilled obj =>
    rw [unpack,effect]
    dsimp only
    cases w.atRef obj with
    | none => rfl
    | some entry =>
      cases entry with
      | iteratorResult _ flag => cases flag <;> rfl
      | _ => rfl

theorem unwrap_eq (w : World) (id : Nat) :
    effect (unwrap id) w = ModuleAwait.unwrap w id := by
  rw [unwrap,sequence,wake_eq,ModuleAwait.unwrap]
  cases ModuleAwait.resume w.clock .unwrap with
  | none => rfl
  | some p =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [next,effect]
    generalize ModuleAwait.packageResult _ _ = pair
    obtain ⟨wrapped,t⟩ := pair
    dsimp only
    rw [effect,Flow.Linear.resume,AsyncTaskComposition.settled_eq]
    dsimp only [integrated,Flow.Linear.projection]
    cases t.clock.engine.settle id wrapped with
    | none => rfl
    | some s =>
      dsimp only [Option.bind_eq_bind,Option.bind,pure]
      rw [sequence,wake_eq]
      cases ModuleAwait.resume {t.clock with engine := s} .next with
      | none => rfl
      | some p =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
        rw [unpack_eq]; rfl

def first (v : V) : Iteration → Action
  | .keys => .done (.fulfilled (.scalar (.text [48])))
  | .values => .done (.fulfilled v)
  | .asynchronous => (clock.lift id (park v)).bind unwrap

theorem first_eq (w : World) (v : V) (k : Iteration) :
    effect (first v k) w = ModuleAwait.first w v k := by
  cases k with
  | keys | values => rfl
  | asynchronous =>
    rw [first,sequence,Flow.Linear.lift_eq,park_eq,ModuleAwait.first]
    dsimp only [clock,Flow.Linear.projection,id]
    cases ModuleAwait.parkNext w.clock v with
    | none => rfl
    | some p => exact unwrap_eq {w with clock := p.2} p.1

theorem unwrap_path {w t : World} {id : Nat} {r : Outcome}
    (h : Flow.Runs machine (unwrap id) w r t) :
    ∃ out mid u, ModuleAwait.Delivered w.clock .unwrap out mid ∧
      u = {w with clock := mid} ∧ Flow.Runs machine (next id out) u r t := by
  rw [unwrap,Flow.Linear.joined] at h
  obtain ⟨out,u,step,rest⟩ := h
  rw [wake_eq] at step
  cases hit : ModuleAwait.resume w.clock .unwrap with
  | none => rw [hit] at step; contradiction
  | some p =>
    obtain ⟨value,last⟩ := p
    rw [hit] at step
    cases step
    exact ⟨_,_,_,ModuleAwait.resumed hit,rfl,rest⟩

end JsProof.Test262.TlaComposition
