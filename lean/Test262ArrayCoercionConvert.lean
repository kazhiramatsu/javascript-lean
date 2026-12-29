import Test262ArrayCoercionRealm
import Test262TypedLocaleResizeDigits

/-!
Coercion uses GetMethod(@@toPrimitive) and both OrdinaryToPrimitive
orders. The inherited valueOf returns the object. Inherited toString
runs the shared tag classifier and @@toStringTag lookup. Each actual
call must receive the original object and an empty argument list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCoercion
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

def read (h : Memory) (i : Nat) (k : Key) := Objects.get inert h i k (.object i) h.nodes.length

def realm : Boxing.Realm Book := ⟨objectProto,fun _ => none,fun s _ _ => s⟩

-- Used only on the current ordinary object. Its tag is determined by
-- the full implementation on its getter and prototype chain.
def tagging : Tagging.Operations Book where
  realm := realm
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get := fun h i k r => Objects.get inert h i k r h.nodes.length

def mark (h : Memory) (hint : Conversion.Hint) : Memory :=
  {h with extra := { h.extra with log := hint :: h.extra.log }}

def find (f : Nat) : Option (Nat × Body) → Option Body
  | some (i,b) => if i = f then some b else none
  | none => none

def calling (h : Memory) (f r : V) (args : List V) : Option Reply := do
  let .object id := f | none
  guard (decide (r = .object h.extra.active.id) && args.isEmpty)
  if id = intrinsicValue then
    let (.normal i,t) ← Lineage.coerce realm (mark h .number) r | none
    return (.normal (.object i),t)
  if id = intrinsicText then return ← Tagging.run tagging (mark h .string) r
  if let some b := find id h.extra.active.value then return body (mark h .number) b
  let b ← find id h.extra.active.string
  return body (mark h .string) b

def callable (h : Memory) : V → Bool
  | .object id =>
    decide (id = intrinsicValue ∨ id = intrinsicText) ||
      (find id h.extra.active.value).isSome || (find id h.extra.active.string).isSome
  | _ => false

def hooks : Conversion.Operations Book := ⟨read,callable,calling⟩

def decimal (n : Number) : Option Text := do
  let k ← Arrays.asLength n
  guard (decide (k < 11 ∧ n = .ofNat k))
  return TypedLocaleResize.decimal k

theorem decimal_agrees {n : Number} {s : Text} (ok : decimal n = some s) :
    NumberText.render n = some s := by
  obtain ⟨i,_,rest⟩ := unpack ok
  obtain ⟨_,bounded,e⟩ := unpack rest
  obtain ⟨small,rfl⟩ := of_decide_eq_true (guarded bounded)
  cases e
  exact TypedLocaleResize.digits i small

def codec : Strings.Codec := ⟨decimal,fun _ => none,fun _ => none⟩

def conversions : Strings.Ops Book :=
  ⟨codec,hooks,2,fun _ _ => none⟩

def offset (h : Memory) (v : V) :=
  (Strings.toNumber conversions h v).map (Outcome.map ArraySearch.truncate)

theorem offset_iff {h : Memory} {v : V} {out : Outcome Book ArraySearch.Offset} :
    offset h v = some out ↔ ∃ raw,
      Strings.Coerced conversions h v .number codec.asNumber raw ∧
      raw.map ArraySearch.truncate = out := by
  constructor
  · intro ok
    obtain ⟨raw,e,eq⟩ := Assign.map_some ok
    exact ⟨raw,Strings.coerce_iff.mp e,eq⟩
  · rintro ⟨raw,e,rfl⟩
    have eq : Strings.toNumber conversions h v = some raw := Strings.coerce_iff.mpr e
    rw [offset,eq];rfl

theorem tag {h : Memory} {r : V} {out : Reply}
    (ok : calling h (.object intrinsicText) r [] = some out) :
    r = .object h.extra.active.id ∧ Tagging.Describes tagging (mark h .string) r out := by
  obtain ⟨_,safe,rest⟩ := unpack ok
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp (guarded safe)).1,Tagging.sound rest⟩

theorem text_iff {h : Memory} {v : V} {out : Outcome Book Text} :
    Strings.toText conversions h v = some out ↔
      Strings.Coerced conversions h v .string codec.asText out := Strings.coerce_iff
end JsProof.Test262.ArrayCoercion
