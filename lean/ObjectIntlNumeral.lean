import ObjectIntlLocaleKind

/-!
ECMA-402 §9.2.7, the nu branch of ResolveLocale. The locale
matcher has already selected a base language. Keep locale-data
membership abstract. An unsupported option cannot erase a supported
extension, and an equal option retains it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Numeral
open Values (Text)
open Options (ascii)

structure Catalog where
  defaultSystem : Text
  supports : Text → Bool
  available : supports defaultSystem = true

structure Request where
  base : Text
  extension : Option Text
  option : Option Text
  deriving Repr, Lean.ToExpr

structure Pick where
  system : Text
  retained : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

structure ResultSlots where
  locale : Text
  system : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def tag (base : Text) (nu : Text) := base ++ (ascii "-u-nu-" ++ nu)

def stage (d : Catalog) : Option Text → Pick
  | none => ⟨d.defaultSystem,false⟩
  | some e => if d.supports e then ⟨e,true⟩ else ⟨d.defaultSystem,false⟩

def revise (d : Catalog) (v : Pick) : Option Text → Pick
  | none => v
  | some opt =>
    if opt ≠ v.system ∧ d.supports opt then ⟨opt,false⟩ else v

def choose (d : Catalog) (x : Request) := revise d (stage d x.extension) x.option

def resolve (d : Catalog) (x : Request) : ResultSlots :=
  let p := choose d x
  ⟨if p.retained then tag x.base p.system else x.base,p.system⟩

theorem requested {d : Catalog} {e : Text} (ok : d.supports e = true) (b : Text) :
    resolve d ⟨b,some e,none⟩ = ⟨tag b e,e⟩ := by
  change ResultSlots.mk (if (stage d (some e)).retained then tag b (stage d (some e)).system
    else b) (stage d (some e)).system = _
  rw [stage,ite_eq_left ok]
  rfl

theorem same {d : Catalog} {e : Text} (ok : d.supports e = true) (b : Text) :
    resolve d ⟨b,some e,some e⟩ = ⟨tag b e,e⟩ := by
  have h : choose d ⟨b,some e,some e⟩ = ⟨e,true⟩ := by
    change revise d (stage d (some e)) (some e) = _
    rw [stage,ite_eq_left ok,revise,ite_eq_right (fun h => h.1 rfl)]
  unfold resolve
  rw [h]; rfl

theorem unsupported {d : Catalog} {opt : Text} (bad : d.supports opt = false)
    (b : Text) (e : Option Text) :
    resolve d ⟨b,e,some opt⟩ = resolve d ⟨b,e,none⟩ := by
  have step : choose d ⟨b,e,some opt⟩ = choose d ⟨b,e,none⟩ := by
    change revise d (stage d e) (some opt) = stage d e
    rw [revise,ite_eq_right (fun h => Bool.noConfusion (bad.symm.trans h.2))]
  unfold resolve
  rw [step]

theorem overriding {d : Catalog} {opt : Text} (ok : d.supports opt = true)
    (b : Text) (e : Option Text) (diff : opt ≠ (stage d e).system) :
    resolve d ⟨b,e,some opt⟩ = ⟨b,opt⟩ := by
  have step : choose d ⟨b,e,some opt⟩ = ⟨opt,false⟩ := by
    change revise d (stage d e) (some opt) = _
    rw [revise,ite_eq_left ⟨diff,ok⟩]
  unfold resolve
  rw [step]; rfl

theorem option_iff (d : Catalog) (b opt : Text) :
    (resolve d ⟨b,none,some opt⟩).system = opt ↔ d.supports opt = true := by
  by_cases h : opt = d.defaultSystem
  · subst opt
    constructor
    · exact fun _ => d.available
    · intro _
      change (revise d ⟨d.defaultSystem,false⟩ (some d.defaultSystem)).system = _
      rw [revise,ite_eq_right (fun x => x.1 rfl)]
  · cases supported : d.supports opt with
    | true => rw [overriding supported b none h]; exact ⟨fun _ => rfl,fun _ => rfl⟩
    | false =>
      rw [unsupported supported]
      exact ⟨fun eq => False.elim (h eq.symm),fun bad => Bool.noConfusion bad⟩

end JsProof.Objects.Intl.Numeral
