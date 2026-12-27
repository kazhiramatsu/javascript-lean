import Test262OwnCheckOrder

/-!
Derive the declarative rules, including early termination in exactly the heap
where conversion stops. The result only inspects an own descriptor after any effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Probe
open Conversion
variable {S : Type} {ops : Operations S} {sym : SymbolId} {visible : Visible}
  {h t : Heap S} {v recv input : V} {i : ObjectId} {k : Key} {api : API}

theorem box_iff {out} : box h v = some out ↔ Boxed h v out := by
  constructor
  · intro p
    cases v with
    | object => cases p; exact .obj
    | symbol => cases p
    | primitive x =>
      cases x <;> cases p
      · exact .undef
      · exact .null
  · intro p; cases p <;> rfl

theorem asKey_iff {out} : asKey v h = some out ↔ IsKey v h out := by
  constructor
  · intro p
    cases v with
    | symbol => cases p; exact .symbol
    | object => cases p
    | primitive x => cases x <;> cases p; exact .text
  · intro p; cases p <;> rfl

theorem toKey_iff {out} : toKey ops sym h v = some out ↔ Keyed ops sym h v out :=
  via_iff Exotic.run_iff asKey_iff

theorem inspect_iff {out} :
    inspect visible api i k h = some out ↔ Inspected visible api i k h out := by
  constructor
  · intro ok
    obtain ⟨_,yes,rest⟩ := unpack ok
    obtain ⟨o,found,hit⟩ := unpack rest
    exact ⟨guarded yes,o,found,(Option.some.inj hit).symm⟩
  · rintro ⟨yes,o,found,rfl⟩
    rw [inspect,yes,found]
    rfl

theorem run_iff {out} :
    run ops sym visible api recv input h = some out ↔ Checked ops sym visible api recv input h out := by
  cases api with
  | hasOwn => exact via_iff box_iff (via_iff toKey_iff inspect_iff)
  | hasOwnProperty | propertyIsEnumerable =>
    exact via_iff toKey_iff (via_iff box_iff inspect_iff)

theorem Checked.unique {out other} (p : Checked ops sym visible api recv input h out)
    (q : Checked ops sym visible api recv input h other) : out = other :=
  Option.some.inj ((run_iff.mpr p).symm.trans (run_iff.mpr q))

theorem static_rejects_first (p : Boxed h recv (.typeError,h)) :
    Checked ops sym visible .hasOwn recv input h (.typeError,h) :=
  Link.typeError p

theorem prototype_throws_first {e} (proto : api ≠ .hasOwn)
    (p : Exotic.Converts ops sym h (some .string) input (.throwValue e,t)) :
    Checked ops sym visible api recv input h (.throwValue e,t) := by
  cases api with
  | hasOwn => exact False.elim (proto rfl)
  | hasOwnProperty | propertyIsEnumerable => exact Link.thrown (Link.thrown p)

theorem prototype_rejects_after (proto : api ≠ .hasOwn)
    (p : Keyed ops sym h input (.normal k,t)) (q : Boxed t recv (.typeError,t)) :
    Checked ops sym visible api recv input h (.typeError,t) := by
  cases api with
  | hasOwn => exact False.elim (proto rfl)
  | hasOwnProperty | propertyIsEnumerable => exact Link.normal p (Link.typeError q)

theorem object_result {o : Object} (shown : visible i k = true)
    (conv : Keyed ops sym h input (.normal k,t)) (ok : t.node i = some o) :
    Checked ops sym visible api (.object i) input h
      (.normal (flag (answer api (o.own k))),t) := by
  cases api with
  | hasOwn => exact Link.normal Boxed.obj (Link.normal conv ⟨shown,o,ok,rfl⟩)
  | hasOwnProperty | propertyIsEnumerable =>
    exact Link.normal conv (Link.normal Boxed.obj ⟨shown,o,ok,rfl⟩)

theorem never_calls_accessor {o : Object} {g s e c} (shown : visible i k = true)
    (conv : Keyed ops sym h input (.normal k,t)) (ok : t.node i = some o)
    (own : o.own k = some (.accessor g s e c)) :
    Checked ops sym visible api (.object i) input h
      (.normal (flag (if api = .propertyIsEnumerable then e else true)),t) := by
  have step := object_result (api := api) shown conv ok
  rw [own] at step
  cases api <;> exact step
end Probe
end JsProof.Test262.OwnCheck
