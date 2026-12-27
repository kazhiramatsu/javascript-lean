import Test262ModuleMetaHeap
import Test262DynamicActiveRealm

/-!
Ordinary objects without a prototype or any of the three conversion keys always fail ToPrimitive. This theorem allows arbitrary unrelated own properties and is independent of the concrete import.meta allocation. The source tests the ordinary names first. Conversion checks the well-known symbol first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMeta
open Objects (Object Key Heap)
open Objects.Conversion (Operations toStringKey valueOfKey)
open Objects.Conversion.Exotic (Converts)
open DynamicActive.Intrinsic (noGetter read conversion)
open Objects.Assign (bind_some_iff)

abbrev Store := Heap Unit

def noOwn (h : Store) (id : Nat) (k : Key) : Option Bool := do
  let obj ← h.node id
  pure (obj.own k).isNone

def missing (h : Store) (id : Nat) : Option Bool := do
  if !(← noOwn h id toStringKey) then return false
  if !(← noOwn h id valueOfKey) then return false
  noOwn h id (.symbol 0)

structure Absent (o : Object) : Prop where
  string : o.own toStringKey = none
  value : o.own valueOfKey = none
  exotic : o.own (.symbol 0) = none

theorem noOwn_iff {h : Store} {id o} (node : h.node id = some o) (k : Key) :
    noOwn h id k = some true ↔ o.own k = none := by
  rw [noOwn,node,Option.bind_eq_bind,Option.bind_some]
  cases o.own k <;> simp only [pure,Option.isNone,Option.some.injEq]
  constructor <;> intro e <;> cases e

theorem missing_iff {h : Store} {id o} (node : h.node id = some o) :
    missing h id = some true ↔ Absent o := by
  constructor
  · intro ok
    unfold missing at ok
    obtain ⟨a,first,ok⟩ := bind_some_iff.mp ok
    cases a with
    | false => cases ok
    | true =>
      change (noOwn h id valueOfKey >>= _) = _ at ok
      obtain ⟨b,second,ok⟩ := bind_some_iff.mp ok
      cases b with
      | false => cases ok
      | true =>
        exact ⟨(noOwn_iff node _).mp first,(noOwn_iff node _).mp second,
          (noOwn_iff node _).mp ok⟩
  · intro absent
    unfold missing
    exact bind_some_iff.mpr ⟨true,(noOwn_iff node _).mpr absent.string,
      bind_some_iff.mpr ⟨true,(noOwn_iff node _).mpr absent.value,
        (noOwn_iff node _).mpr absent.exotic⟩⟩

theorem null_lookup {h : Store} {id o k} (node : h.node id = some o)
    (last : o.prototype = none) (absent : o.own k = none) :
    read h id k = some (.normal .undef,h) :=
  Objects.get_iff.mp ⟨none,.missing node absent last,.absent⟩

-- The only global assumption on callability is that undefined is
-- non-callable. No getter or method is reachable, and arbitrary other
-- own descriptors are permitted.
theorem cannot_convert {h : Store} {id o} (node : h.node id = some o)
    (last : o.prototype = none) (guarded : missing h id = some true)
    (ops : Operations Unit) (usesGet : ops.get = read)
    (undef : ops.callable h .undef = false) :
    Converts ops 0 h (some .string) (.object id) (.typeError,h) := by
  have absent := (missing_iff node).mp guarded
  have lookup {k} (noneHere : o.own k = none) :
      ops.get h id k = some (.normal .undef,h) := by
    rw [usesGet]
    exact null_lookup node last noneHere
  apply Objects.Conversion.Exotic.FromObject.fallback
    (method := .undef) (t := h) (lookup absent.exotic) rfl
  exact Objects.Conversion.Ordinary.fallback
    (second := (.normal none,h)) (.skipped (lookup absent.string) undef)
    (.skipped (lookup absent.value) undef)

theorem blocked {h : Store} {id o} (node : h.node id = some o)
    (last : o.prototype = none) (guarded : missing h id = some true) :
    Objects.Conversion.Exotic.run conversion 0 h (some .string) (.object id) =
      some (.typeError,h) :=
  Objects.Conversion.Exotic.run_iff.mpr (cannot_convert node last guarded conversion rfl rfl)

end JsProof.Test262.DynamicMeta
