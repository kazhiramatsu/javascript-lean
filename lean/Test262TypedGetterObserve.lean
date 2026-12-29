import Test262TypedGetterRead

/-!
ECMA-262 §§23.2.3.2–4, .21 and .38. Each read starts on the
concrete prototype with the instance as receiver. The shared prototype
owns an accessor and the prototype call runs against the live receiver.
All lengths are small enough for exact non-negative Number products.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Selection factories tracks)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number string)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family raises same finish nat)
open Assignments (ascii)

open TypedArrayFamily (address projection holder_node own_key)
open TypedArrayStates (inherited_getter)
open TypedArrayBrands (Observation)
open TypedArrays (live_iff live_length)

def Returned (l : Layout) (cap : Capacity) (g : Getter) (v : V) :=
  let h := projection l.kind .prototype g.key
  let k := TypedArrayProperties.propertyKey g.key
  ∀ fallback : Calls Unit,
    Get (TypedArrayInstances.dispatch (l.store cap) fallback) h (address .prototype l.kind) k
      target 2 (.normal v,h)

def value (l : Layout) (units : Nat) : Getter → V
  | .buffer => .object bufferId
  | .length => number units
  | .byteOffset => number l.offset
  | .byteLength => number (units*l.kind.bytes)
  | .tag => string l.kind.name

theorem read_live {l : Layout} {n count : Nat}
    (fits : l.view.Fits n) (len : (l.record (.live n)).length = some count) (g : Getter) :
    Returned l (.live n) g (value l count g) := by
  have ok : enter (l.store (.live n)) target [] g.entry.route =
      some (.returned (value l count g)) := by
    cases g with
    | buffer | tag => rfl
    | length =>
      change some (Observation.returned (number ((l.record (.live n)).length.getD 0))) = _
      rw [len];rfl
    | byteLength =>
      change some (Observation.returned (number (((l.record (.live n)).length.getD 0)*l.kind.bytes))) = _
      rw [len];rfl
    | byteOffset =>
      have good : (l.record (.live n)).outOfBounds = false := live_iff.mpr fits
      change some (Observation.returned (number (if (l.record (.live n)).outOfBounds then 0 else l.offset))) = _
      rw [good];rfl
  exact inherited_getter ok

def Name (e : Element) :=
  let h := projection e .constructor (.named "name")
  let i := address .constructor e
  ∀ fn : Calls Unit, Get fn h i (key "name") (.object i) 1 (.normal (string e.name),h)

theorem named (e : Element) : Name e := by
  intro fn
  refine ⟨_,.own (holder_node e .constructor (.named "name")) ?_,
    .data (w:=false) (e:=false) (c:=true)⟩
  exact own_key _ _ _

def Width (e : Element) :=
  let h := projection e .constructor (.named "BYTES_PER_ELEMENT")
  let i := address .constructor e
  ∀ fn : Calls Unit, Get fn h i (key "BYTES_PER_ELEMENT") (.object i) 1
    (.normal (number e.bytes),h)

theorem width (e : Element) : Width e := by
  intro fn
  refine ⟨_,.own (holder_node e .constructor (.named "BYTES_PER_ELEMENT")) ?_,
    .data (w:=false) (e:=false) (c:=false)⟩
  exact own_key _ _ _

def Small (n : Nat) := n ≤ 128

theorem small {n : Nat} (ok : Small n) (e : Element) :
    n*e.bytes ≤ ArraySearch.limit :=
  Nat.le_trans (Nat.mul_le_mul ok (show e.bytes ≤ 8 by cases e <;> decide)) (by decide)

def Exact (n : Nat) :=
  DataViews.toIndex (Number.ofNat n) = .ok n

theorem exact_width {n : Nat} (ok : Small n) (e : Element) : Exact (n*e.bytes) :=
  DataViews.index_natural (small ok e)

def Direct (n : Nat) (e : Element) (g : Getter) (v : V) :=
  Built (.direct n) e .passthrough ∧
  Returned ⟨e,0,some n⟩ (.live (n*e.bytes)) g v

theorem direct {n : Nat} (ok : Small n) (e : Element) (g : Getter) :
    Direct n e g (value ⟨e,0,some n⟩ n g) := by
  have yes : (Request.direct n).ok e = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans ok (by decide)),rfl⟩
  have fits : (Layout.mk e 0 (some n)).view.Fits (n*e.bytes) :=
    TypedArraySetup.in_bounds yes .passthrough
  exact ⟨TypedArraySetup.built (flags:=⟨false,false,false⟩) yes (.head _),
    read_live fits (live_length fits) g⟩

def Via (n : Nat) (e : Element) (f : Factory) (g : Getter) (v : V) :=
  Built (.via n) e f ∧
  Returned ((Request.via n).layout e f) (.live (n*e.bytes)) g v

theorem via {n : Nat} {flags : Features} {f : Factory} (ok : Small n) (e : Element)
    (member : f ∈ factories .mutable flags) (g : Getter) :
    Via n e f g (value ((Request.via n).layout e f) n g) := by
  have yes : (Request.via n).ok e = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans ok (by decide)),rfl⟩
  have fits := TypedArraySetup.in_bounds yes f
  refine ⟨TypedArraySetup.built yes member,read_live fits ?_ g⟩
  rw [TypedArrayStates.Layout.record,live_length fits]
  change some ((if tracks f then none else some n).getD ((n*e.bytes - 0) / e.bytes)) = some n
  rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive]
  cases tracks f <;> rfl
end JsProof.Test262.TypedGetter
