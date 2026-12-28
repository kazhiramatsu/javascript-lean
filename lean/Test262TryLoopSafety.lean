import Test262TryLoopSemantics

/-!
Even a suppressed harness exception cannot turn the profile into a success. Every reached statement, loop tick, catch clause and finalizer preserves or increases the failure count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
open GeneratorMeta (unpack)
open TryFlow (Action Outcome)

def Safe (a : Action Store Value) : Prop :=
  ∀ s out, a s = some out → s.failed ≤ out.2.failed

def Monitored (c : Code) : Prop := ∀ scope, Safe (c scope)

theorem assign_failed {k op x s out} (ok : assign k op x s = some out) :
    s.failed = out.2.failed := by
  obtain ⟨_,_,h⟩ := unpack ok
  obtain ⟨_,_,h⟩ := unpack h
  cases h
  rfl

theorem update_failed {inc s t} (ok : update inc s = some t) : s.failed = t.failed := by
  cases inc with
  | none => cases ok;rfl
  | some k =>
    rw [update] at ok
    cases eq : assign k .inc 1 s with
    | none => rw [eq] at ok;cases ok
    | some z => rw [eq] at ok;cases ok;exact assign_failed eq

theorem monitored_simple (a : Simple) : Monitored (simple a) := by
  intro scope s out run
  cases a with
  | empty | stop | next | unbound => cases run;exact Nat.le_refl _
  | fail => cases run;exact Nat.le_succ _
  | update => exact Nat.le_of_eq (assign_failed run)
  | message =>
    rw [simple] at run
    obtain ⟨value,_,run⟩ := unpack run
    cases value <;> cases run <;> exact Nat.le_succ _
  | raise | declare =>
    rw [simple] at run
    obtain ⟨_,_,run⟩ := unpack run
    cases run
    exact Nat.le_refl _

theorem monitored_sequence {a b} (ha : Monitored a) (hb : Monitored b) :
    Monitored (sequence a b) := by
  intro scope s out h
  obtain ⟨⟨e,t⟩,left,h⟩ := unpack h
  have first : s.failed ≤ t.failed := ha scope s _ left
  cases e with
  | normal v =>
    cases v with
    | none => exact Nat.le_trans first (hb scope t _ h)
    | some x =>
      obtain ⟨w,right,h⟩ := unpack h
      cases h
      have last := hb scope t w right
      exact Nat.le_trans first last
  | _ => cases h;exact first

theorem monitored_branch {a} (ha : Monitored a) (r op v) :
    Monitored (branch r op v a) := by
  intro scope s out h
  obtain ⟨_,_,h⟩ := unpack h
  obtain ⟨b,_,h⟩ := unpack h
  cases b with
  | false => cases h;exact Nat.le_refl _
  | true =>
    obtain ⟨_,right,h⟩ := unpack h
    cases h
    have verified := ha scope _ _ right
    exact verified

theorem handle_failed {c scope r t k} (hc : Monitored c)
    (ok : TryFlow.Handled (handler k c scope) r t) : r.2.failed ≤ t.2.failed := by
  cases k with
  | absent =>
    have h := TryFlow.handled_iff.mpr ok
    cases h
    exact Nat.le_refl _
  | clause name =>
    rw [handler] at ok
    cases ok with
    | bypass => exact Nat.le_refl _
    | caught _ h =>
      have verified := hc _ _ _ h
      exact verified

theorem clean_failed {f scope r t fin} (hf : Monitored f)
    (ok : TryFlow.Cleaned .undef (finallyCode fin f scope) r t) : r.2.failed ≤ t.2.failed := by
  cases fin with
  | false =>
    have h := TryFlow.cleaned_iff.mpr ok
    cases h
    exact Nat.le_refl _
  | true =>
    have eq : finallyCode true f scope =
        some (fun s => f scope {s with finalized := s.finalized+1}) := rfl
    rw [eq] at ok
    cases ok with
    | normal h _ | abrupt h _ =>
      have verified := hf scope _ _ h
      exact verified

theorem monitored_protect {b c f} (hb : Monitored b) (hc : Monitored c)
    (hf : Monitored f) (k fin) : Monitored (protect b k c fin f) := by
  intro scope s out h
  obtain ⟨r,t,body,hand,done⟩ := protect_iff.mp h
  have entered := hb scope _ _ body
  exact Nat.le_trans entered
    (Nat.le_trans (handle_failed hc hand) (clean_failed hf done))

def lastStore : Next Store Value → Store
  | .done out => out.2
  | .more _ s => s

theorem step_failed {key limit inc b scope pre prior s p} (hb : Monitored b)
    (tick : Step (loop key limit inc b scope) pre prior s p) :
    s.failed ≤ (lastStore p).failed := by
  cases tick with
  | stopped => exact Nat.le_refl _
  | exit _ body _ =>
    have verified := hb scope _ _ body
    exact verified
  | more _ body _ update => exact Nat.le_trans (hb scope _ _ body) (Nat.le_of_eq (update_failed update))

theorem trace_failed {key limit inc b scope pre prior s n out} (hb : Monitored b)
    (trace : Trace (loop key limit inc b scope) n pre prior s out) :
    s.failed ≤ out.2.failed := by
  induction trace with
  | done one => exact step_failed hb one
  | more first _ ih => exact Nat.le_trans (step_failed hb first) ih

theorem monitored (p : Stmt) : Monitored (compile p) := by
  induction p with
  | simple => exact monitored_simple _
  | sequence _ _ first second => exact monitored_sequence first second
  | branch _ _ _ _ yes => exact monitored_branch yes _ _ _
  | protect _ _ _ _ _ body h f => exact monitored_protect body h f _ _
  | cycle _ _ _ _ _ body =>
    intro scope s out run
    obtain ⟨_,_,ran⟩ := cycle_iff.mp run
    exact trace_failed body ran

end JsProof.Test262.TryLoop
