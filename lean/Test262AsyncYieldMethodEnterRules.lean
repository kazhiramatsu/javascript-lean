import Test262AsyncYieldMethodStartRules

/-!
A missing delegate return with a native promise subscribes before
the conversion reaction runs. A null method with a plain argument
needs only the unwrap reaction. A missing throw closes before adoption.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldMethod
open Async (Outcome unitResult)

def twoValue : Async.Value := .scalar (.number (.ofNat 2))

inductive Enter (f : Nat) (s : State) : Form → Async.Value → State → Ops → Prop
  | caught {op t ops} : Caught f s op t ops →
      Enter f s (.caught op) (packet 0) t ops
  | nullReturn : Enter f s .nullReturn (packet 0) s
      [.alloc,.settle f (.fulfilled twoValue),.on f (.unwrapped 3),.on 3 (.check 4),
       .alloc,.settle (f+1) unit,.on (f+1) (.adopt 4 1)]
  | missingReturn : Enter f s .missingReturn (packet 0) s
      [.alloc,.settle f (.fulfilled twoValue),.alloc,.on f (.convert (f+1)),
       .on (f+1) (.unwrapped 3),.on 3 (.check 4),.alloc,.settle (f+2) unit,.on (f+2) (.adopt 4 1)]
  | nullThrow {t ops} : TransferJob s f 4 (issue s.heap .raise .undef) t ops →
      Enter f s .nullThrow (packet 0) t (ops ++ adopt (nextSlot f ops) 4 1)

theorem enter_iff {form f s v t ops} : enter form f s v = some (t,ops) ↔ Enter f s form v t ops := by
  constructor
  · intro h
    obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
    rw [(Async.Value.same_iff ..).mp (AsyncEdge.guard_true ok)]
    cases form with
    | caught => exact .caught (caught_iff.mp h)
    | nullReturn => cases h; exact .nullReturn
    | missingReturn => cases h; exact .missingReturn
    | nullThrow =>
      obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
      cases h
      exact .nullThrow (transfer_iff.mp step)
    | _ => cases h
  · intro h
    cases h with
    | caught step =>
      rw [enter,AsyncEdge.allowed ((Async.Value.same_iff ..).mpr rfl)]
      exact caught_iff.mpr step
    | nullThrow step =>
      rw [enter,AsyncEdge.allowed ((Async.Value.same_iff ..).mpr rfl)]
      change rejected f s = _
      rw [rejected,transfer_iff.mpr step]
      rfl
    | _ => rfl

inductive Observe (p : Program) (s : State) (slot : Nat) (r : Async.Outcome) : State → Ops → Prop
  | success : seen p.form s r = some p.expected →
      Observe p s slot r {s with compared := some p.expected} [.settle slot unit]
  | failure {xs} : seen p.form s r = some xs → xs ≠ p.expected →
      Observe p s slot r {s with compared := some xs} [.settle slot (.rejected (.testError 0))]

theorem observe_iff {p s slot r t ops} :
    observe p s slot r = some (t,ops) ↔ Observe p s slot r t ops := by
  constructor
  · intro h
    obtain ⟨xs,read,h⟩ := AsyncEdge.bind_some h
    dsimp only at h
    by_cases eq : xs = p.expected
    · rw [ite_eq_left eq] at h
      subst xs
      cases h
      exact .success read
    · rw [ite_eq_right eq] at h
      cases h
      exact .failure read eq
  · intro h
    cases h with
    | success read =>
      rw [observe,read]
      dsimp only [bind,Option.bind]
      rw [ite_eq_left rfl]
      rfl
    | failure read ne =>
      rw [observe,read]
      dsimp only [bind,Option.bind]
      rw [ite_eq_right ne]
      rfl

end JsProof.Test262.AsyncYieldMethod
