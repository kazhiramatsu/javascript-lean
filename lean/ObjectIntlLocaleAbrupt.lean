import ObjectIntlLocaleLength

/-!
LengthOfArrayLike failures precede index reads. In a custom exception
case the object is fresh and its inherited constructor is precisely
the constructor from the helper invocation. No unsupported conversion is
interpreted as a throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Locales.Length
open Options (field)
open Strings (Coerced)
open Values (Number)

def Direct (k : Kind) :=
  Get calls (log (start k) first) 5 (field "length") (.object 5) 2
    (.throwValue (.object 8),finish k)

def Nested (k : Kind) :=
  Get calls (log (start k) first) 5 (field "length") (.object 5) 2
    (.normal (.object 4),log (start k) first) ∧
  Coerced ops (log (start k) first) (.object 4) .number ops.codec.asNumber
    (.throwValue (.object 8),finish k)

def Path (k : Kind) := match k with
  | .length => Direct k
  | _ => Nested k

structure Thrown (k : Kind) : Prop where
  path : Path k
  prototype : ∀ call, Get call (start k) 2 (field "prototype") (.object 2) 1
    (.normal (.object 3),start k)
  fresh : (start k).node 8 = none
  allocated : (finish k).node 8 = some error
  identified : ∀ call, Get call (finish k) 8 (field "constructor") (.object 8) 2
    (.normal (.object 2),finish k)
  events : (finish k).extra = k.trace
  abrupt : obtainLength (start k) = some (hit k)

theorem paths (k : Kind) : Path k := by
  cases k with
  | length => exact get_iff.mpr (by rfl)
  | lookup n => cases n <;> exact ⟨get_iff.mpr (by rfl),Strings.coerce_iff.mp (by rfl)⟩
  | method n => cases n <;> exact ⟨get_iff.mpr (by rfl),Strings.coerce_iff.mp (by rfl)⟩

theorem Nested.ends {k} (h : Nested k) : obtainLength (start k) = some (hit k) := by
  have found : read (start k) 5 (field "length") =
      some (.normal (.object 4),log (start k) first) := get_iff.mp h.1
  have thrown : Strings.toNumber ops (log (start k) first) (.object 4) =
      some (.throwValue (.object 8),finish k) := Strings.coerce_iff.mpr h.2
  rw [obtainLength,found]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [thrown]; rfl

theorem thrown (k : Kind) : Thrown k := by
  refine ⟨paths k,fun _ => get_iff.mpr (by rfl),rfl,rfl,fun _ => get_iff.mpr (by rfl),rfl,?_⟩
  cases k with
  | length => rfl
  | lookup n => exact Nested.ends (paths (.lookup n))
  | method n => exact Nested.ends (paths (.method n))

theorem symbol_type :
    Get calls (log symbolic first) 5 (field "length") (.object 5) 2
      (.normal (.symbol primitive),log symbolic first) ∧
    Coerced ops (log symbolic first) (.symbol primitive) .number ops.codec.asNumber
      (.typeError,log symbolic first) ∧
    obtainLength symbolic = some (.typeError,log symbolic first) :=
  ⟨get_iff.mpr (by rfl),Strings.coerce_iff.mp (by rfl),rfl⟩

theorem Thrown.interrupt {k} (h : Thrown k) (A : Type)
    (next : Nat → Store → Option (Outcome (List Event) A)) :
    (obtainLength (start k)).bind (fun r => r.bind next) =
      some (.throwValue (.object 8),finish k) := by
  rw [h.abrupt]
  rfl

end JsProof.Objects.Intl.Locales.Length
