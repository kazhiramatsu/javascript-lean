import Test262ProxyOriginDispatch

/-!
Forward an assignment to a missing property with Receiver = proxy. The fresh
fields reach the definition trap even if the target is not extensible.
A saved descriptor survives a subsequent invariant failure.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s t : World} {k : Key} {e : Effect}

theorem edit_visible {d d'} (edited : s.change (.define k d) = some t)
    (valid : Properties.validate s.target.extensible (s.target.own k) d = some d') :
    t.target.own k = some d' ∧ t.plan = s.plan ∧ t.revoked = s.revoked := by
  rw [World.change] at edited
  obtain ⟨_,_,next⟩ := unpack edited
  rw [editTarget,valid] at next
  cases next
  exact ⟨Object.own_put _ _ _,rfl,rfl⟩

theorem closed_visible (edited : s.change .prevent = some t) :
    t.target.extensible = false ∧ t.target.properties = s.target.properties ∧
      t.plan = s.plan ∧ t.revoked = s.revoked := by
  rw [World.change] at edited
  obtain ⟨_,_,next⟩ := unpack edited
  cases next
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem assignment_route {v b}
    (valid : s.accepts (.write k v) = true) (live : s.revoked = false)
    (trap : s.plan.handler = .method .defineProperty b)
    (absent : s.target.own k = none)
    (ordinary : (s.target.prototype.isSome && decide (k = key "__proto__")) = false) :
    Resolves s (.write k v) (.trap (.define k (.full (.fresh v))) b) := by
  refine .forwarded valid live ?_ (alt := .define k (.full (.fresh v))) ?_ ?_
  · rw [trap]; rfl
  · rw [fallback,trap]
    change forwarded s.target k v = _
    rw [forwarded,absent,ordinary]; rfl
  · rw [trap]; rfl

theorem refusal_after_capture {v}
    (valid : s.accepts (.write k v) = true) (live : s.revoked = false)
    (trap : s.plan.handler = .method .defineProperty (.capture 2))
    (absent : s.target.own k = none)
    (ordinary : (s.target.prototype.isSome && decide (k = key "__proto__")) = false)
    (closed : s.target.extensible = false) :
    Invokes s (.write k v) ⟨.defineProperty,.raised .incompatible,some (.full (.fresh v))⟩ := by
  refine ⟨_,assignment_route valid live trap absent ordinary,.called ?_⟩
  rw [call,Integrity.Proxy.honorsDefine,absent,closed]
  rfl

theorem capture_preserved {v}
    (valid : s.accepts (.write k v) = true) (live : s.revoked = false)
    (trap : s.plan.handler = .method .defineProperty (.capture 2))
    (absent : s.target.own k = none)
    (ordinary : (s.target.prototype.isSome && decide (k = key "__proto__")) = false)
    (closed : s.target.extensible = false) :
    let d := Properties.Fields.full (.fresh v)
    let result := {s with saved := some (0,d)}
    Ran s [.throws .typeError (.write k v),.descriptor]
      ([.caught .defineProperty .incompatible,.descriptor d],result) := by
  exact .more (.throws (refusal_after_capture valid live trap absent ordinary closed) rfl rfl)
    (.more (.descriptor rfl) .done)

theorem capture_on_success {v}
    (valid : s.accepts (.write k v) = true) (live : s.revoked = false)
    (trap : s.plan.handler = .method .defineProperty (.capture 2))
    (absent : s.target.own k = none)
    (ordinary : (s.target.prototype.isSome && decide (k = key "__proto__")) = false)
    (extensible : s.target.extensible = true) :
    let d := Properties.Fields.full (.fresh v)
    let result := {s with saved := some (0,d)}
    Ran s [.perform (.write k v),.descriptor] ([.descriptor d],result) := by
  have ran : Invokes s (.write k v) ⟨.defineProperty,.accepted,some (.full (.fresh v))⟩ := by
    refine ⟨_,assignment_route valid live trap absent ordinary,.called ?_⟩
    rw [call,Integrity.Proxy.honorsDefine,absent,extensible]
    rfl
  exact .more (.perform ran rfl) (.more (.descriptor rfl) .done)

theorem commit_stable (caller : Nat) :
    (e.commit caller s).plan = s.plan ∧ (e.commit caller s).target = s.target ∧
    (e.commit caller s).revoked = s.revoked := by
  rw [Effect.commit]
  cases e.capture <;> exact ⟨rfl,rfl,rfl⟩

theorem Step.revoked {es c} (ok : Step s c (es,t)) (off : s.revoked = true) :
    t.revoked = true := by
  cases ok with
  | change hit =>
    rw [World.change] at hit
    obtain ⟨_,_,hit⟩ := unpack hit
    obtain ⟨_,_,hit⟩ := unpack hit
    cases hit; exact off
  | revoke hit =>
    rw [World.revoke] at hit
    cases h : s.plan.revocable <;> rw [h] at hit <;> cases hit
    rfl
  | descriptor => exact off
  | throws | perform | array => exact (commit_stable 0).2.2.trans off

theorem Ran.revoked {es cs} (ok : Ran s cs (es,t)) (off : s.revoked = true) :
    t.revoked = true := by
  suffices ∀ {out}, Ran s cs out → s.revoked = true → out.2.revoked = true from
    this ok off
  clear ok off
  intro out valid
  induction valid with
  | done => exact fun x => x
  | more head _ tail => exact fun h => tail (head.revoked h)

theorem success_hosts {p : Program} {hosts}
    (ok : p.Success hosts) : hosts = 0 ∨ hosts = 1 := by
  rw [← ok.1]
  cases p.plan.origin with
  | current => exact .inl rfl
  | constructor | evaluated => exact .inr rfl
end JsProof.Test262.ProxyOrigin
