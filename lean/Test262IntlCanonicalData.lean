import Test262IntlCanonicalSyntax
import ObjectIntlOptionMethods
import Test262IntlLanguageTagsSite

/-!
Whole-call semantics for data-only inputs. Values and receivers are
evaluated before calling the intrinsic. The returned object is fresh
also when the input was a dense array. A missing length reads through
the full unmodified Object.prototype chain prior to ToNumber.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonical
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Canonical (Tags Ops plain collect output collectInput Selected Created)
open Intl.Locales (text)
open Intl.Options (field)
open ArrayCallback.Dense (base)

def calls : Calls Unit := fun _ _ _ h => (.typeError,h)
def strings := Intl.Options.Coercion.ops 11
def standard := plain calls strings 1 2
def bareObject (withKey : Bool) :=
  let o := ({prototype:=some 0} : Object)
  if withKey then o.put (field "a") (.fresh (ArrayCallback.indexValue 0)) else o

def linked : Ops Unit :=
  {standard with indexed := {base calls with get := fun h i k => get calls h i k (.object i) 2}}

def initial : Store := ⟨[{}, {prototype:=some 0},{prototype:=some 0}],()⟩
def Source.ops : Source → Ops Unit
  | .bare _ => linked
  | _ => standard

def Source.home : Source → Store
  | .array xs => (initial.allocate (output 1 xs)).2
  | .bare key => (initial.allocate (bareObject key)).2
  | _ => initial

def Source.ready : Source → Store
  | .tag s => (.array [s] : Source).home
  | other => other.home

def Source.value : Source → V
  | .tag s => text s
  | .omitted => .undef
  | .array _ | .bare _ => .object 3

def Source.tags : Source → Tags
  | .array xs => xs
  | .tag s => [s]
  | _ => []

theorem empty (key : Bool) : collectInput linked (.bare key : Source).home (.object 3) =
    some (.normal [],(.bare key : Source).home) := by
  cases key <;> rfl

structure PassedRow (input : Source) (expected : Tags) : Prop where
  selection : Selected [] input.tags expected
  unique : expected.Nodup
  contents : ∀ name, name ∈ expected ↔ ∃ raw ∈ input.tags, Intl.Canonical.Admitted raw name
  request : collectInput input.ops input.home input.value = some (.normal expected,input.ready)
  fresh : Created 1 input.ready expected
  result : ∀ self, Intl.Canonical.run input.ops input.home self input.value =
    some (Intl.Canonical.normal 1 input.ready expected)

def valid (src : Source) (xs : Tags) :=
  decide (src.tags.length ≤ Arrays.maxLength) && decide (xs.length ≤ Arrays.maxLength) &&
    decide (collect [] src.tags = some xs)

theorem passed {src : Source} {ys} (ok : valid src ys = true) : PassedRow src ys := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
  have runs : collectInput src.ops src.home src.value = some (.normal ys,src.ready) := by
    have collectOK := ok.2
    cases src with
    | omitted => cases collectOK; rfl
    | bare key => cases collectOK; exact empty key
    | tag s => exact Intl.Canonical.one calls strings collectOK
    | array xs =>
      exact Intl.Canonical.dense (raw:=xs) (proto:=some 1) calls strings
        (Heap.node_allocate initial (output 1 xs)) ok.1.1 collectOK
  have proof := Intl.Canonical.selected ok.2
  have out := Intl.Canonical.success runs ok.1.2
  have p : src.ops.arrayProto = 1 := by cases src <;> rfl
  rw [p] at out
  refine ⟨proof,proof.nodup .nil,?_,runs,out.1,out.2⟩
  intro name
  rw [proof.contents]
  exact ⟨fun h => h.resolve_left (fun no => by cases no),Or.inr⟩

end JsProof.Test262.IntlCanonical
