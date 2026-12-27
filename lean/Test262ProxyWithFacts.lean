import Test262ProxyWithResolution

/-!
Surface invariants linking selection to concrete trap, getter and hold effects.
An absent reduction is distinct from either thrown or normal completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Proxies (honorsOwn hide_iff)
variable {s t u : World} {i target : ObjectId} {x : String} {v : V} {e : Fault}
  {o : Object} {scope : Scope}

theorem unmodelled_not_caught {k} {op : Eval Unit}
    (absent : op.run s = none) : (catches k op).run s = none := by
  rw [catches]; dsimp only; rw [absent]; rfl

theorem revoked_first {link : Wrapper}
    (hit : find i s.wrappers = some link) (off : link.off = true) :
    (actual i).run s = some (.abrupt .revoked,s) := by
  rw [actual,chain_normal (show readWorld.run s = some (.normal s,s) from rfl)]
  rw [hit]
  dsimp only
  rw [off]; rfl

theorem has_dead {link : Wrapper}
    (hit : find i s.wrappers = some link) (off : link.off = true) :
    (hasProperty i x).run s = some (.abrupt .revoked,s) := by
  rw [hasProperty]; exact chain_abrupt (revoked_first hit off)

theorem has_fault
    (live : (actual i).run s = some (.normal target,t))
    (trap : (notify i .has (key x)).run t = some (.abrupt e,u)) :
    (hasProperty i x).run s = some (.abrupt e,u) := by
  rw [hasProperty,chain_normal live]
  exact chain_abrupt trap

theorem has_true
    (live : (actual i).run s = some (.normal target,t))
    (trap : (notify i .has (key x)).run t = some (.normal (some v),u))
    (yes : Objects.Properties.truthy v = true) :
    (hasProperty i x).run s = some (.normal true,u) := by
  rw [hasProperty,chain_normal live,chain_normal trap]
  dsimp only
  rw [yes]; rfl

theorem has_false
    (live : (actual i).run s = some (.normal target,t))
    (trap : (notify i .has (key x)).run t = some (.normal (some v),u))
    (no : Objects.Properties.truthy v = false) (current : u.ordinary target = some o) :
    (hasProperty i x).run s = some
      (if honorsOwn o (key x) none then .normal false else .abrupt .invariant,u) := by
  rw [hasProperty,chain_normal live,chain_normal trap]
  dsimp only
  rw [no]
  have obj : (inspectWorld fun w => w.ordinary target).run u = some (.normal o,u) :=
    repack current rfl
  change ((inspectWorld fun w => w.ordinary target) >>= _).run u = _
  rw [chain_normal obj]
  cases honorsOwn o (key x) none <;> rfl

theorem cannot_hide {d : Descriptor}
    (live : (actual i).run s = some (.normal target,t))
    (trap : (notify i .has (key x)).run t = some (.normal (some v),u))
    (no : Objects.Properties.truthy v = false) (current : u.ordinary target = some o)
    (entry : o.own (key x) = some d) (locked : d.configurable = false ∨ o.extensible = false) :
    (hasProperty i x).run s = some (.abrupt .invariant,u) := by
  rw [has_false live trap no current]
  cases hidden : honorsOwn o (key x) none with
  | false => rfl
  | true =>
    obtain ⟨configurable,extensible⟩ := (hide_iff entry).mp hidden
    cases locked with
    | inl h => cases h.symm.trans configurable
    | inr h => cases h.symm.trans extensible

theorem mask_failure
    (threw : (get i unscopables).run s = some (.abrupt e,t)) :
    (checkMask i x).run s = some (.abrupt e,t) := by
  rw [checkMask]; exact chain_abrupt threw

theorem mask_result {a : V}
    (object : (get i unscopables).run s = some (.normal (.object target),t))
    (field : (get target (key x)).run t = some (.normal a,u)) :
    (checkMask i x).run s = some (.normal (!Objects.Properties.truthy a),u) := by
  have h : (blocked x (.object target)).run t = some (.normal (Objects.Properties.truthy a),u) := by
    rw [blocked,chain_normal field]; rfl
  rw [checkMask,chain_normal object,chain_normal h]; rfl

theorem blocked_outer {a : V} {r : World}
    (own : (probe .resolve i x).run s = some (.normal true,t))
    (object : (get i unscopables).run t = some (.normal (.object target),u))
    (field : (get target (key x)).run u = some (.normal a,r))
    (yes : Objects.Properties.truthy a = true) :
    (resolve x (i::scope)).run s = (resolve x scope).run r := by
  have hit := mask_result object field
  rw [yes] at hit
  exact pass_outer (selected_iff.mpr (.present own hit))

theorem getter_abrupt {k : Key} {captured : Scope}
    (clear : (s.emit (.getter i k)).lexicalClear captured "Test262Error" = true) :
    (getter i k ⟨captured,.raises⟩).run s = some (.abrupt .getter,s.emit (.getter i k)) := by
  have h : (event (.getter i k)).run s = some (.normal (),s.emit (.getter i k)) := rfl
  rw [getter,chain_normal h]
  dsimp only
  rw [chain_normal (show readWorld.run _ = some (.normal (s.emit (.getter i k)),_) from rfl)]
  rw [clear]; rfl

theorem getter_remove {k : Key} {captured : Scope} {counter base name : String}
    (inc : (s.emit (.getter i k)).bump captured counter = some t)
    (removed : t.remove captured base name = some u) :
    (getter i k ⟨captured,.remove counter base name⟩).run s =
      some (.normal (.primitive .null),u) := by
  have h : (event (.getter i k)).run s = some (.normal (),s.emit (.getter i k)) := rfl
  have a : (alter fun w => w.bump captured counter).run (s.emit (.getter i k)) =
      some (.normal (),t) := repack inc rfl
  have b : (alter fun w => w.remove captured base name).run t =
      some (.normal (),u) := repack removed rfl
  rw [getter,chain_normal h]
  dsimp only
  rw [chain_normal a,chain_normal b]; rfl
end JsProof.Test262.ProxyWith
