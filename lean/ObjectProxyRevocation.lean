import ObjectProxyInvoke

/-!
ECMA-262 §§10.5.12, 10.5.14 and 28.2.2.1. A callable proxy keeps its
internal [[Call]] when its target and handler slots are cleared. The
revoker itself releases its reference first. The first failure occurs
before any handler lookup or target invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

namespace Revocation

structure State where
  retained : Option ObjectId
  slot : Link
  deriving Repr, DecidableEq

abbrev Store := Heap State

def created (proxy target handler : ObjectId) : State :=
  ⟨some proxy,.live target handler⟩

def release (h : Store) : Store := {h with extra.retained := none}

def revoke (h : Store) : Outcome State Value :=
  match h.extra.retained with
  | none => (.normal .undef,h)
  | some _ => (.normal .undef,{release h with extra.slot := .revoked})

def links (proxy : ObjectId) : Links State :=
  fun h i => if i = proxy then h.extra.slot else .ordinary

theorem cleared {proxy target handler : ObjectId} {h : Store}
    (fresh : h.extra = created proxy target handler) :
    links proxy h proxy = .live target handler ∧ (release h).extra.retained = none ∧
    (release h).extra.slot = .live target handler ∧
    revoke h = (.normal .undef,{h with extra := ⟨none,.revoked⟩}) := by
  rw [links,ite_eq_left (Eq.refl proxy),revoke]
  cases h with
  | mk nodes state =>
    change state = _ at fresh
    cases fresh
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem twice (h : Store) : revoke (revoke h).2 = revoke h := by
  cases h with
  | mk nodes state =>
    cases state with
    | mk ref slot => cases ref <;> rfl

theorem no_dispatch {m : Machine State} {i : ObjectId} {h : Store}
    (disabled : m.links h i = .revoked) (self : Value) (args : List Value) (budget : Nat) :
    call m (budget+1) h i self args = some (.typeError,h) :=
  only_revoked disabled

theorem after_revocation {m : Machine State} {i target handler : ObjectId} {h : Store}
    (link : m.links = links i) (fresh : h.extra = created i target handler)
    (self : Value) (args : List Value) (budget : Nat) :
    call m (budget+1) (revoke h).2 i self args = some (.typeError,(revoke h).2) := by
  apply no_dispatch
  rw [link,(cleared fresh).2.2.2,links,ite_eq_left (Eq.refl i)]

end Revocation

end JsProof.Objects.Proxies.Forward
