import Test262IntlConstructionFacts
import Test262IntlLocaleRangeNumbers
import ObjectIntlConstraintRead
import ObjectIntlOptionRange
import ObjectIntlCanonicalDense
import ObjectIntlResolveOrder

/-!
Fresh intrinsic projection. Only option keys are read on
Object.prototype. Allocate the literal, the receiver, the optional
locale array and the thrown object at distinct locations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInvalidOptions
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl
open Intl.Constraint (Column)
open IntlConstruction (ctor proto calls initial ops)
open Options (ascii)
open IntlLocaleRange (codec)
open ArrayCallback.Dense (buffer)

namespace Scene
def strings := {Options.Range.ops with codec:=codec}
def lists := Canonical.plain calls strings 0 11
def en := Locales.text (ascii "en")
def locales (empty : Bool) : V := if empty then .object 12 else en
def tags (empty : Bool) : Canonical.Tags := if empty then [] else [ascii "en"]

def initialFor (s : Service) (bag : Object) : Store :=
  let h := (initial s).setNode 0 {}
  let h := (h.allocate {prototype:=some 0}).2
  let h := (h.allocate (buffer (some 0) [])).2
  (h.allocate bag).2

def made (s : Service) (bag : Object) :=
  ((initialFor s bag).allocate (ConstructorRealm.instanceObject proto)).2

def stage (s : Service) (bag : Object) (empty : Bool) : Store :=
  if empty then made s bag else ((made s bag).allocate (buffer (some 0) [en])).2

theorem selected (s : Service) (bag : Object) : IntlConstruction.Selected s (initialFor s bag) :=
  ⟨IntlConstruction.registered _,get_iff.mpr rfl,
    get_iff.mpr (by cases s <;> rfl),get_iff.mpr rfl⟩

theorem allocate (s : Service) (bag : Object) :
    instanceAt (ops (initialFor s bag)) (fun _ => proto) ctor (initialFor s bag) =
      some (.normal 14,made s bag) := by
  let h := initialFor s bag
  have got : Get (ops h).calls h ctor ConstructorRealm.protoKey (.object ctor)
      (ops h).fuel (.normal (.object proto),h) := (selected s bag).prototype
  rw [instanceAt,ConstructorRealm.own_object got]
  rfl

theorem normalized (s : Service) (bag : Object) (empty : Bool) :
    Canonical.collectInput lists (made s bag) (locales empty) =
      some (.normal (tags empty),stage s bag empty) := by
  cases empty with
  | true =>
    exact Canonical.dense (raw:=[]) (proto:=some 0) calls strings rfl (by decide) rfl
  | false =>
    exact Canonical.one (tag:=ascii "en") calls strings (by rfl)

theorem start (s : Service) (bag : Object) (empty : Bool) {A : Type} (next : Resolve.Continue Unit A) :
    Resolve.construct s (ops (initialFor s bag)) (fun _ => proto) ctor lists
      (locales empty) (.object 13) (initialFor s bag) next =
      next 14 (tags empty) (.object 13) (stage s bag empty) := by
  rw [Resolve.allocated (allocate s bag),Resolve.start,normalized]
  cases s <;> rfl

theorem literal (s : Service) (bag : Object) (empty : Bool) :
    (stage s bag empty).node 0 = some {} ∧
    (stage s bag empty).node 11 = some {prototype:=some 0} ∧
    (stage s bag empty).node 13 = some bag :=
  by cases empty <;> exact ⟨rfl,rfl,rfl⟩

end Scene
end JsProof.Test262.IntlInvalidOptions
