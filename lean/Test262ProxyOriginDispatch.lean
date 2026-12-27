import Test262ProxyOrigin

/-!
Revocation precedes lookup. Only the selected callable trap may run. A handler can
throw independently of the target, even for a constructor whose body itself throws.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s : World} {op : Request} {e f : Effect}

theorem Invokes.unique (left : Invokes s op e) (right : Invokes s op f) : e = f :=
  Option.some.inj ((invoke_iff.mpr left).symm.trans (invoke_iff.mpr right))

theorem revoked_first (valid : s.accepts op = true) (revoked : s.revoked = true) :
    Invokes s op ⟨op.method,.raised .revoked,none⟩ :=
  ⟨_,.revoked valid revoked,.revoked⟩

theorem not_callable (valid : s.accepts op = true) (live : s.revoked = false)
    (bad : s.plan.handler.lookup op.method = .invalid) :
    Invokes s op ⟨op.method,.raised .notCallable,none⟩ := by
  refine ⟨_,.direct valid live ?_,.invalid⟩
  rw [select,bad]

theorem selected {b : Body} (valid : s.accepts op = true) (live : s.revoked = false)
    (found : s.plan.handler.lookup op.method = .callable b)
    (result : call s.target op b = some e) : Invokes s op e := by
  refine ⟨_,.direct valid live ?_,.called result⟩
  rw [select,found]

theorem callback_escapes (valid : s.accepts op = true) (live : s.revoked = false)
    (found : s.plan.handler.lookup op.method = .callable .raises) :
    Invokes s op ⟨op.method,.raised .callback,none⟩ :=
  selected valid live found rfl

theorem primitive_construct {v : V} (valid : s.accepts .construct = true)
    (live : s.revoked = false)
    (found : s.plan.handler.lookup .construct = .callable (.returns v))
    (nonObject : ∀ i, v ≠ .object i) :
    Invokes s .construct ⟨.construct,.raised .badResult,none⟩ := by
  refine selected valid live found ?_
  cases v with
  | primitive _ | symbol _ => rfl
  | object i => exact False.elim (nonObject i rfl)

theorem arguments_apply (valid : s.accepts (.apply false) = true) (live : s.revoked = false)
    (found : s.plan.handler.lookup .apply = .callable (.actual 2)) :
    Invokes s (.apply false) ⟨.apply,.arguments,none⟩ := selected valid live found rfl

theorem arguments_construct (valid : s.accepts .construct = true) (live : s.revoked = false)
    (found : s.plan.handler.lookup .construct = .callable (.actual 1)) :
    Invokes s .construct ⟨.construct,.arguments,none⟩ := selected valid live found rfl

theorem builtin_error_current {m d} {c : Cause} (kind : c.kind = ErrorKind.typeError)
    (caller handler : Nat) :
    Effect.origin ⟨m,.raised c,d⟩ caller handler = caller := by
  cases c <;> first | rfl | cases kind

theorem callback_origin (caller handler : Nat) (m d) :
    Effect.origin ⟨m,.raised .callback,d⟩ caller handler = handler := rfl

theorem array_origin (caller handler : Nat) (m d) :
    Effect.origin ⟨m,.arguments,d⟩ caller handler = caller := rfl

theorem descriptor_origin (caller : Nat) (h : World) (m v d) :
    (Effect.commit ⟨m,v,some d⟩ caller h).saved = some (caller,d) := rfl

theorem read_frozen {k x y a}
    (valid : s.accepts (.read k) = true) (live : s.revoked = false)
    (found : s.plan.handler.lookup .get = .callable (.returns (.primitive y)))
    (frozen : s.target.own k = some (.data x false a false))
    (different : Objects.Value.primitive y ≠ x) :
    Invokes s (.read k) ⟨.get,.raised .incompatible,none⟩ := by
  refine selected valid live found ?_
  have no : Proxies.honorsRead (.primitive y) (some (.data x false a false)) = false := by
    cases ok : Proxies.honorsRead (.primitive y) (some (.data x false a false)) with
    | true => exact False.elim (different ((Proxies.frozen_read x (.primitive y) a).mp ok))
    | false => rfl
  change (do
      let reason ← incompatible (Proxies.honorsRead (.primitive y) (s.target.own k))
      pure (Effect.mk .get (.raised reason) none)) = _
  rw [frozen,no]
  rfl
end JsProof.Test262.ProxyOrigin
