import Test262TypedPowerLimitReject
import Test262TypedWith

/-!
Construct all accepted numeric source images using the ordinary factory
schedule. The narrow source syntax contains no observable operations
between failures, and no change to the original byte store is permitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPowerLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word number Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises)
open ByteConversions (Column)
open Objects.Compound.Power (Engine Inputs ExactAt)
open ArraySearch (toLength truncate limit)
set_option exponentiation.threshold 4096

open TypedSearch (Data physical)
open TypedWith (method)
open TypedSpan (Every every)

def ready (xs : Column) (cs : List Call) :=
  decide (xs.length ≤ 10) && cs.any (fun c => c.index.uses) &&
    (Family.numeric.elements true).all (Data.list xs).source.valid &&
    cs.all (Call.invalid xs.length)

def Invoked (engine : Engine) (xs : Column) (cs : List Call)
    (e : Element) (f : Factory) (le : Bool) :=
  let d := Data.list xs
  let req := (d.source.sample e).request
  TypedRange.Lookup "with" method (req.layout e f) (.live (req.capacity e)) ∧
  ∃ bytes, TypedCtorNew.Made d.source e f le bytes ∧
    TypedSearch.Slot d e f false (physical d e f le bytes) ∧
    TypedWith.Image (physical d e f le bytes) xs ∧
    Ordered engine (physical d e f le bytes) cs

structure Replacement (engine : Engine) (xs : Column) (cs : List Call) : Prop where
  power : cs.any (fun c => c.index.uses) = true
  loop : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun e => Invoked engine xs cs e f le)
      (Family.numeric.elements half)) flags.factories

theorem replace {engine : Engine} {xs : Column} {cs : List Call}
    (exactAt : ExactAt engine 2 53) (ok : ready xs cs = true) :
    Replacement engine xs cs := by
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨small,used⟩,valid⟩,calls⟩ := ok
  refine ⟨used,fun flags off half le => every fun f member => TypedArrayFamily.visits_iff.mpr ?_⟩
  intro e ctor
  have kind := ((Family.numeric.admitted e half).mp ctor).1
  have covered := (Family.numeric.admitted e true).mpr ⟨kind,.inl rfl⟩
  have input := (checked_all _ _).mp valid e covered
  have factory := TypedSearch.member (m:=.all) (flags:=flags) (f:=f) (fun _ => off) member
  obtain ⟨bytes,made⟩ := Data.prepared (d:=.list xs) (flags:=flags) factory input le
  have view := TypedSearch.stored made ((Data.list xs).corresponds (.inl rfl) kind)
  have image : TypedWith.Image (physical (.list xs) e f le bytes) xs :=
    ⟨view.size,TypedSpan.indexed view.size small view.reads⟩
  exact ⟨TypedWith.lookup _ _,bytes,made,TypedSearch.slot made false,image,
    ordered image.size exactAt calls⟩
end JsProof.Test262.TypedPowerLimit
