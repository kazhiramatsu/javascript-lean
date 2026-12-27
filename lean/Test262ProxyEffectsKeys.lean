import Test262ProxyEffects

/-!
Results of CreateListFromArrayLike must retain symbol identity before filtering.
Accepted projections from non-extensible targets enumerate exactly the same keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {o : Object} {k : Key} {ks : List Key} {vs : List V} {enum : Bool}

theorem duplicate_type_error (two : keys vs = some (k :: k :: ks)) :
    ownKeys o enum vs = .typeError := by
  rw [ownKeys,two]
  dsimp only
  cases ok : Proxies.honorsKeys o (k :: k :: ks) with
  | false => rfl
  | true =>
    have nodup := ((Proxies.honorsKeys_iff _ _).mp ok).1
    exact False.elim ((List.nodup_cons.mp nodup).1 (.head _))

theorem non_key_error {v : V} {tail} (bad : (∀ s, v ≠ .primitive (.text s)) ∧
    (∀ id, v ≠ .symbol id)) :
    ownKeys o enum (v :: tail) = .typeError := by
  cases v with
  | object _ => rfl
  | symbol id => exact False.elim (bad.2 id rfl)
  | primitive p =>
    cases p with
    | text s => exact False.elim (bad.1 s rfl)
    | _ => rfl

theorem accepted_keys {out} (ok : ownKeys o enum vs = .normal out) :
    ∃ raw, keys vs = some raw ∧ Proxies.honorsKeys o raw = true ∧
      out = .names (names o enum raw) := by
  rw [ownKeys] at ok
  cases found : keys vs with
  | none => rw [found] at ok; cases ok
  | some raw =>
    rw [found] at ok
    dsimp only at ok
    cases valid : Proxies.honorsKeys o raw with
    | false => rw [valid] at ok; cases ok
    | true => rw [valid] at ok; cases ok; exact ⟨raw,rfl,valid,rfl⟩

theorem closed_names {out} (closed : o.extensible = false) :
    ownKeys o enum vs = .normal out ↔
    ∃ raw, keys vs = some raw ∧ raw.Nodup ∧ (∀ k, k ∈ raw ↔ k ∈ o.ownKeys) ∧
      out = .names (names o enum raw) := by
  constructor
  · intro ok
    obtain ⟨raw,converted,valid,shape⟩ := accepted_keys ok
    obtain ⟨unique,exactly⟩ := (Proxies.closed_keys closed).mp valid
    exact ⟨raw,converted,unique,exactly,shape⟩
  · rintro ⟨raw,converted,unique,exactly,rfl⟩
    have valid := (Proxies.closed_keys closed).mpr ⟨unique,exactly⟩
    rw [ownKeys,converted]
    dsimp only
    rw [valid]; rfl

theorem fixed_member {out d} (ok : ownKeys o enum vs = .normal out)
    (present : o.own k = some d) (fixed : d.configurable = false) :
    ∃ raw, keys vs = some raw ∧ k ∈ raw := by
  obtain ⟨raw,converted,valid,_⟩ := accepted_keys ok
  exact ⟨raw,converted,Proxies.fixed_key present fixed valid⟩

theorem hidden_symbol (id : Nat) : names o enum (.symbol id :: ks) = names o enum ks := rfl

theorem unfiltered_order (s : Text) :
    names o false (.string s :: ks) = s :: names o false ks := rfl

theorem missing_enumerable (s : Text) (missing : o.own (.string s) = none) :
    names o true (.string s :: ks) = names o true ks := by
  rw [names,missing]; rfl

theorem omitted_vs_undefined (v : V) (setter : Option ObjectId) (enumerable : Bool) :
    Proxies.honorsRead v (some (.accessor none setter enumerable false)) = true ↔
      v = .undef := by
  rw [Proxies.honorsRead,decide_eq_true_eq]

theorem no_setter (o : Object) (k : Key) (getter : Option ObjectId)
    (enumerable strict reflect : Bool) (value : V)
    (blocked : o.own k = some (.accessor getter none enumerable false)) :
    scalar strict o (flag true) (.set k value reflect) = some .typeError := by
  rw [scalar,blocked]; rfl
end JsProof.Test262.ProxyEffects
