import Test262TryCatchEnvironment

/-!
A bound catch name wins over all outer bindings. A missing outer identifier throws ReferenceError after the handler exits. The fresh frame is discarded on every completion, preserving the updated heap and all other lexical bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCatch
open JsProof.Objects.Compound
open GeneratorMeta (unpack repack)

theorem missing {strict x h t}
    (absent : Env.Resolves (context strict x) h scopes (.normal none,t)) :
    read strict x h = some (.thrown (.object 5),t) := by
  unfold read
  exact repack (Env.resolve_iff.mpr absent) rfl

theorem local_read (strict : Bool) (x : String) (v : V) (rest : Frame) (h : World) :
    read strict x (enter h ((x,v)::rest)) =
      some (.normal (some v),enter h ((x,v)::rest)) := by
  have loadHit : (context strict x).load (enter h ((x,v)::rest)) 1 = some v := by
    change lookup x ((x,v)::rest) = some v
    rw [lookup,ite_eq_left rfl]
  unfold read
  apply repack (Env.resolve_iff.mpr
    (Env.Resolves.found (r := .frame 1) (rest := [.frame 0,.object 1 false])
      (t := enter h ((x,v)::rest)) (by rw [Env.has,loadHit];rfl)))
  change (Env.read (context strict x) (enter h ((x,v)::rest)) (some (.frame 1)) >>= _) = _
  rw [Env.read,loadHit]
  rfl

theorem wrote_iff {strict x v s w} :
    write strict x v s = some w ↔
    ∃ ptr t, Env.Resolves (context strict x) s scopes (.normal (some ptr),t) ∧
      Env.write (context strict x) t ptr v = some (.normal (),w) := by
  constructor
  · intro hit
    unfold write at hit
    obtain ⟨⟨status,t⟩,found,hit⟩ := unpack hit
    cases status with
    | normal ptr =>
      cases ptr with
      | some loc =>
        obtain ⟨⟨status,u⟩,set,hit⟩ := unpack hit
        cases status with
        | normal uval => cases uval; cases hit; exact ⟨_,_,Env.resolve_iff.mp found,set⟩
        | _ => cases hit
      | none => cases hit
    | _ => cases hit
  · rintro ⟨_,_,found,set⟩
    unfold write
    exact repack (Env.resolve_iff.mpr found) (repack set rfl)

theorem exit_iff {cells body s r w} :
    localBlock cells body s = some (r,w) ↔
    ∃ t, body (enter s cells) = some (r,t) ∧ w = enter t s.extra.inside := by
  constructor
  · intro hit
    unfold localBlock at hit
    obtain ⟨⟨status,t⟩,ran,hit⟩ := unpack hit
    cases hit
    exact ⟨_,ran,rfl⟩
  · rintro ⟨_,hit,rfl⟩
    exact repack hit rfl

theorem restored {cells body s r w}
    (hit : localBlock cells body s = some (r,w)) :
    w.extra.inside = s.extra.inside ∧
    ∃ t, body (enter s cells) = some (r,t) ∧ w.nodes = t.nodes ∧
      w.extra.lexical = t.extra.lexical := by
  obtain ⟨_,ok,rfl⟩ := exit_iff.mp hit
  exact ⟨rfl,_,ok,rfl,rfl⟩

theorem caught_local (strict : Bool) (name : String) (v : V) (h : World) :
    TryFlow.Execution .undef (TryFlow.raise v)
      (some (catchAs name (read strict name))) none h (.normal (some v),h) :=
  (TryFlow.caught_iff (t := h) (x := v) rfl).mpr
    ⟨(.normal (some v),h),exit_iff.mpr ⟨_,local_read strict name v [] h,rfl⟩,rfl⟩

theorem not_captured {strict x h t v}
    (absent : Env.Resolves (context strict x) h scopes (.normal none,t)) :
    TryFlow.Execution .undef (TryFlow.raise v)
      (some (catchAs x (read strict x))) none h (.normal (some v),h) ∧
      read strict x h = some (.thrown (.object 5),t) :=
  ⟨caught_local strict x v h,missing absent⟩

theorem reference_instance (g lex o) :
    referenceCheck (realm g lex o) (.object 5) = some true ∧
      referenceCheck (realm g lex o) (.object 3) = some false := by
  exact ⟨rfl,rfl⟩

end JsProof.Test262.TryCatch
