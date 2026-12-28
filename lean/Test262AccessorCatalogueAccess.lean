import Test262AccessorCatalogueRealm

/-!
Resolved references follow actual prototype links in one realm. Each step yields a certificate for ordinary Get for every possible getter callback, with both input and output heap identical. The observed typeof only consults the original value and its callable bit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCatalogue
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key Heap)
open IntrinsicType (Path Callability typeOf)

variable {S : Type}

/-- A successful check always found a data descriptor. A missing field,
an accessor, and running out of search depth all fail closed. -/
def data (h : Heap S) (i : ObjectId) (k : Key) : Option V := do
  let some ⟨_,.data v ..⟩ ← Objects.search h i k 4 | none
  pure v

def Reads (h : Heap S) (i : ObjectId) (k : Key) (v : V) :=
  ∃ owner w e c, Objects.Search h i k 4 (some ⟨owner,.data v w e c⟩)

section Data
variable {h : Heap S} {i : ObjectId} {k : Key} {v : V}

theorem data_iff : data h i k = some v ↔ Reads h i k v := by
  constructor
  · intro ok
    obtain ⟨hit,found,ok⟩ := unpack ok
    cases hit with
    | none => cases ok
    | some hit =>
      obtain ⟨owner,d⟩ := hit
      cases d with
      | accessor => cases ok
      | data value w e c =>
        cases ok
        exact ⟨owner,w,e,c,Objects.search_iff.mpr found⟩
  · rintro ⟨_,_,_,_,path⟩
    exact repack path.run rfl

theorem Reads.unchanged (ok : Reads h i k v) (call : Objects.Calls S) (receiver : V) :
    Objects.Get call h i k receiver 4 (.normal v,h) := by
  obtain ⟨_,_,_,_,hit⟩ := ok
  exact ⟨_,hit,.data⟩

end Data

def resolve (h : Heap S) (gl : ObjectId) : Path → Option V
  | .global name => data h gl (key name)
  | .field name k => do
    let .object i ← data h gl (key name) | none
    data h i (key k)
  | .member name k => do
    let .object i ← data h gl (key name) | none
    let .object j ← data h i (key "prototype") | none
    data h j (key k)

section Paths
inductive Resolved (h : Heap S) (gl : ObjectId) : Path → V → Prop
  | global : Reads h gl (key name) v → Resolved h gl (.global name) v
  | field : Reads h gl (key name) (.object i) → Reads h i (key k) v →
      Resolved h gl (.field name k) v
  | member : Reads h gl (key name) (.object i) → Reads h i (key "prototype") (.object j) →
      Reads h j (key k) v → Resolved h gl (.member name k) v

end Paths
variable {h : Heap S} {v : V}
theorem resolve_iff : resolve h gl path = some v ↔ Resolved h gl path v := by
  constructor
  · intro ok
    cases path with
    | global name => exact .global (data_iff.mp ok)
    | field name k =>
      obtain ⟨base,got,ok⟩ := unpack ok
      cases base with
      | object id => exact .field (data_iff.mp got) (data_iff.mp ok)
      | _ => cases ok
    | member name k =>
      obtain ⟨base,got,ok⟩ := unpack ok
      cases base with
      | object id =>
        obtain ⟨proto,found,ok⟩ := unpack ok
        cases proto with
        | object other => exact .member (data_iff.mp got) (data_iff.mp found) (data_iff.mp ok)
        | _ => cases ok
      | _ => cases ok
  · intro ok
    cases ok with
    | global seen => exact data_iff.mpr seen
    | field seen got => exact repack (data_iff.mpr seen) (data_iff.mpr got)
    | member seen found got => exact repack (data_iff.mpr seen) (repack (data_iff.mpr found) (data_iff.mpr got))

theorem unique (a : Resolved h gl path v) (b : Resolved h gl path u) : v = u :=
  Option.some.inj ((resolve_iff.mpr a).symm.trans (resolve_iff.mpr b))

def valueMethod : ObjectId :=
  match Objects.search realm Family.object.proto (key "valueOf") 4 with
  | some (some ⟨_,.data (.object j) ..⟩) => j
  | _ => 0

/-- Object.toString comes from Function.prototype. Object.valueOf comes
from Object.prototype after one additional step up the same chain. -/
theorem inherited :
    ∃ toStr valOf,
      Objects.search realm Family.object.global (key "toString") 4 =
        some (some ⟨Family.function.proto,.data (.object toStr) true false true⟩) ∧
      Objects.search realm Family.object.global (key "valueOf") 4 =
        some (some ⟨Family.object.proto,.data (.object valOf) true false true⟩) ∧
      callable toStr = true ∧ callable valOf = true := by
  exact ⟨firstId .function,valueMethod,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AccessorCatalogue
