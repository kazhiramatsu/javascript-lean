import Test262ComputedAbrupt

/-!
Laws for conversion order, fresh harness errors and assertion-specific
execution witnesses. These statements are independent of Test262 filenames.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.KeyAbrupt
open Values Objects

theorem call_not_callable {s : Scope} {f} (missing : s.callable f = none)
    (h : Store) (receiver : JSVal) (args : List JSVal) :
    call s h f receiver args = some (typeError h) := by
  rw [call,missing]
  rfl

theorem call_throws {s : Scope} {f} (throws : s.callable f = some (.closure .raising))
    (h : Store) (receiver : JSVal) (args : List JSVal) :
    ∃ ready : Store, ∃ id proto after,
      call s h f receiver args = some
        ⟨.error (.thrown (.object id)),after,[.invoke f receiver args]⟩ ∧
      ready.node id = none ∧ after.node id = some (errorInstance proto []) ∧
      after.extra.cell = h.extra.cell ∧ ∀ a, findSlot after a = findSlot h a := by
  obtain ⟨_,proto,ready,id,after,_,fresh,free,allocated,_,cell,slots⟩ := throw_fresh h []
  refine ⟨ready,id,proto,after,?_,free,allocated,cell,slots⟩
  rw [call,throws]
  change (do
    let out ← raise h
    return out.record [.invoke f receiver args]) = _
  rw [raise,fresh]
  rfl

theorem fallback {s : Scope} {h id e}
    (missing : getMethodValue h id .exotic = some .undef)
    (converted : ordinary s id [.toString,.valueOf] h = some e) :
    convertObject s h id = some (e.record [.read id .exotic]) := by
  rw [convertObject,missing]
  change (do
    let out ← ordinary s id [.toString,.valueOf] h
    return out.record [.read id .exotic]) = _
  rw [converted]
  rfl

theorem skip_noncallable {s : Scope} {h id key methods f e}
    (found : getMethodValue h id key = some f)
    (missing : s.callable f = none)
    (remaining : ordinary s id methods h = some e) :
    ordinary s id (key::methods) h = some (e.record [.read id key]) := by
  rw [ordinary,found]
  rw [Option.bind_eq_bind,Option.bind_some,missing]
  change (do
    let result ← ordinary s id methods h
    return result.record [.read id key]) = _
  rw [remaining]
  rfl

theorem no_exotic_fallback {s : Scope} {h id callable}
    (found : getMethodValue h id .exotic = some (.object callable))
    (missing : s.callable (.object callable) = none) :
    convertObject s h id = some ((typeError h).record [.read id .exotic]) := by
  rw [convertObject,found]
  change (do
    let applied ← call s h (.object callable) (.object id) [stringHint]
    let out ← applied.continue exoticResult
    return out.record [.read id .exotic]) = _
  rw [call_not_callable missing]
  rfl

theorem exotic_object_invalid {s : Scope} {h id callable returned after events}
    (found : getMethodValue h id .exotic = some (.object callable))
    (result : call s h (.object callable) (.object id) [stringHint] =
      some ⟨.ok (.object returned),after,events⟩) :
    convertObject s h id = some ⟨.error .typeError,after,.read id .exotic::events⟩ := by
  rw [convertObject,found]
  change (do
    let applied ← call s h (.object callable) (.object id) [stringHint]
    let out ← applied.continue exoticResult
    return out.record [.read id .exotic]) = _
  rw [result]
  change some (Evaluation.mk (.error .typeError) after (.read id .exotic::(events ++ []))) = _
  rw [List.append_nil]

theorem Matches.unique {h f a b} (left : Matches h f a) (right : Matches h f b) :
    a = b := by
  cases left <;> cases right <;> rfl

theorem Satisfied.agreement {s h a o after b o' after'}
    (first : Satisfied s h a o after) (second : Satisfied s h b o' after')
    (key : a.definition.term = b.definition.term) :
    a.expected = b.expected ∧ o.events = o'.events ∧ after = after' := by
  obtain ⟨matchA,fa,ea,runA,resA,clsA,logA,stateA,_⟩ := first
  obtain ⟨matchB,fb,eb,runB,resB,clsB,logB,stateB,_⟩ := second
  rw [key,runB] at runA
  cases runA
  rw [resB] at resA
  cases resA
  exact ⟨matchA.symm.trans ((clsA.unique clsB).trans matchB),
    logA.symm.trans logB,stateA.symm.trans stateB⟩

theorem Satisfied.blocked {s h a o after}
    (hit : Satisfied s h a o after) (change : Definition)
    (same : change.term = a.definition.term) (k : Continuation) :
    change.attempt s h k = a.definition.attempt s h k := by
  obtain ⟨_,_,out,first,stop,_,_,_,blocked⟩ := hit
  rw [blocked k,Definition.attempt,same,first]
  exact out.short stop _

theorem Checked.at_assertion {s h xs a ys trace last}
    (ok : Checked s h (xs ++ a::ys) trace last) :
    ∃ before after pre o post,
      trace = pre ++ o::post ∧ Checked s h xs pre before ∧
      Satisfied s before a o after ∧ Checked s after ys post last := by
  induction xs generalizing h trace with
  | nil =>
    cases ok with
    | next hit tail => exact ⟨_,_,[],_,_,rfl,.done,hit,tail⟩
  | cons x xs ih =>
    rw [List.cons_append] at ok
    cases ok with
    | next hit tail =>
      obtain ⟨before,after,pre,o,post,eq,prev,current,rest⟩ := ih tail
      exact ⟨before,after,_::pre,o,post,congrArg (List.cons _) eq,.next hit prev,current,rest⟩
end JsProof.Test262.Classes.KeyAbrupt
