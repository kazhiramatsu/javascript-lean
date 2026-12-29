import ObjectIteratorGate
import ObjectProxyDispatch

/-! ECMA-262 (2025) §§7.4, 10.5.8 and 27.1.4. Validate arguments
before looking up next on an object receiver. A failed validation
performs IteratorClose, observing the return trap even when the
prior error supersedes the second failure. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.ProxyGuard
open Guard (Context Edition Need Check Prepared Validated validate)
open Keyed.Constructor (nextKey)
open Assignment.Closing (invoke returnKey)
variable {S : Type}

def read (px : Proxies.Hooks S) (c : Context S) (i : ObjectId) (h : Heap S) (k : Key) :=
  Proxies.get px c.hooks.call h i k (.object i)

def after (px : Proxies.Hooks S) (c : Context S) (i : ObjectId) :
    Check S → Option (Prepared S)
  | (.normal k,t) => (read px c i t nextKey).map
      (Outcome.map fun fn => (k,(⟨i,fn⟩ : Record)))
  | (.typeError,t) => (read px c i t returnKey).map
      (fun got => Assignment.Closing.finish .typeError (invoke c.hooks i got))
  | (.throwValue e,t) => (read px c i t returnKey).map
      (fun got => Assignment.Closing.finish (.throwValue e) (invoke c.hooks i got))

inductive After (px : Proxies.Hooks S) (c : Context S) (i : ObjectId) :
    Check S → Prepared S → Prop where
  | captured : read px c i t nextKey = some got →
      After px c i (.normal k,t) (got.map fun fn => (k,(⟨i,fn⟩ : Record)))
  | invalid : read px c i t returnKey = some got →
      After px c i (.typeError,t) (.typeError,(invoke c.hooks i got).2)
  | thrown : read px c i t returnKey = some got →
      After px c i (.throwValue e,t) (.throwValue e,(invoke c.hooks i got).2)

def enter (px : Proxies.Hooks S) (c : Context S) (ed : Edition) (need : Need)
    (h : Heap S) (arg : Value) (i : ObjectId) :=
  (validate c ed h arg need).bind (after px c i)

def Entered (px : Proxies.Hooks S) (c : Context S) (ed : Edition) (need : Need)
    (h : Heap S) (arg : Value) (i : ObjectId) (out : Prepared S) :=
  ∃ checked, Validated c ed h arg need checked ∧ After px c i checked out

variable {px : Proxies.Hooks S} {c : Context S} {ed : Edition} {need : Need}
  {h : Heap S} {arg : Value} {i : ObjectId} {checked : Check S} {out : Prepared S}

theorem after_iff : after px c i checked = some out ↔ After px c i checked out := by
  constructor
  · intro ok
    obtain ⟨tag,t⟩ := checked
    cases tag with
    | normal =>
      obtain ⟨_,got,rfl⟩ := Assign.map_some ok
      exact .captured got
    | typeError =>
      obtain ⟨_,got,rfl⟩ := Assign.map_some ok
      exact .invalid got
    | throwValue =>
      obtain ⟨_,got,rfl⟩ := Assign.map_some ok
      exact .thrown got
  · intro proof
    cases proof with
    | captured got | invalid got | thrown got => rw [after,got]; rfl

theorem enter_iff : enter px c ed need h arg i = some out ↔ Entered px c ed need h arg i out := by
  constructor
  · intro ok
    obtain ⟨x,val,rest⟩ := Assign.bind_some_iff.mp ok
    exact ⟨x,Guard.validate_iff.mp val,after_iff.mp rest⟩
  · rintro ⟨x,val,rest⟩
    exact Assign.bind_some_iff.mpr ⟨x,Guard.validate_iff.mpr val,after_iff.mpr rest⟩

theorem invalid_iff (bad : c.callable h arg = false) :
    enter px c ed .function h arg i = some out ↔
      ∃ got, read px c i h returnKey = some got ∧ out = (.typeError,(invoke c.hooks i got).2) := by
  constructor
  · intro ok
    obtain ⟨checked,val,rest⟩ := enter_iff.mp ok
    have eq := Guard.validate_iff.mpr val
    rw [validate,ite_eq_right (by rw [bad]; decide)] at eq
    cases eq
    cases rest with
    | invalid got => exact ⟨_,got,rfl⟩
  · rintro ⟨got,hit,rfl⟩
    exact enter_iff.mpr ⟨_,.invalid bad,.invalid hit⟩

theorem ordinary (simple : ∀ t, px.link t i = .ordinary) :
    enter px c ed need h arg i = Guard.enter c ed need h arg (.object i) := by
  rw [enter,Guard.enter]
  cases validate c ed h arg need with
  | none => rfl
  | some checked =>
    obtain ⟨tag,t⟩ := checked
    change after px c i (tag,t) = Guard.after c i (tag,t)
    cases tag with
    | normal =>
      rw [after,read,Proxies.get,Proxies.dispatch,simple,Guard.after,direct]
      cases Objects.get c.hooks.call t i nextKey (.object i) t.nodes.length with
      | none => rfl
      | some result => obtain ⟨exit,z⟩ := result; cases exit <;> rfl
    | typeError | throwValue =>
      rw [after,read,Proxies.get,Proxies.dispatch,simple,Guard.after,Assignment.Closing.close]
      cases Objects.get c.hooks.call t i returnKey (.object i) t.nodes.length <;> rfl

end JsProof.Objects.Iteration.ProxyGuard
