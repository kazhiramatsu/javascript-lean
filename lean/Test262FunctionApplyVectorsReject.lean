import Test262FunctionApplyVectorsFailure

/-! The outer list is read before the inner target check. A failing length getter is distinguished from both validation errors and recorded without any invocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

def OuterFailure (a b c v : V) :=
  applied basic 32 nested (supplied [a,b,c]) v = some (.typeError,supplied [a,b,c])

theorem field {a b c : V} {k : Key} {v : V} {e f : Bool}
    (own : (FunctionCallVectors.vector [a,b,c]).own k = some (.data v true e f)) :
    basic.get (supplied [a,b,c]) 4 k = some (.normal v,supplied [a,b,c]) := by
  change Objects.get inert (supplied [a,b,c]) 4 k (.object 4) 15 = _
  exact get_iff.mp ⟨_,.own (o:=FunctionCallVectors.vector [a,b,c]) rfl own,.data⟩

theorem triple (a b c : V) :
    Collected basic (supplied [a,b,c]) 4 32 [a,b,c] (supplied [a,b,c]) := by
  let h := supplied [a,b,c]
  refine ⟨3,h,⟨num 3,h,ArraySearch.truncate (.ofNat 3),?_,rfl,ArraySearch.length_nat (by decide)⟩,
    by decide,.next (s:=h) ?_ (.next (s:=h) ?_ (.next (s:=h) ?_ .done))⟩
  · exact field (e:=false) (f:=false) (by rfl')
  · exact field (e:=true) (f:=true) (by rfl')
  · exact field (e:=true) (f:=true) (by rfl')
  · exact field (e:=true) (f:=true) (by rfl')

def InvalidArray (v : V) :=
  ∀ h, applyWith .function callable basic 32 done h targetId selfId v = some (.typeError,h)

def LengthFailure (e : V) :=
  Failed (searchWith (throwing e)) aborting 4 32 (some e) aborting ∧
  applied (searchWith (throwing e)) 32 done aborting selfId = some (.throwValue e,aborting) ∧
  aborting.extra.calls = 0

theorem failed_length (e : V) : LengthFailure e := ⟨.inl (by rfl'),abort _,rfl⟩

structure Errors where
  badTargets : List V
  a : V
  b : V
  c : V
  badLists : List V
  raises : V
  caught : V
  deriving Repr, Lean.ToExpr

def rejects (es : Errors) :=
  FunctionCallVectors.forEach nonFunction es.badTargets &&
    FunctionCallVectors.forEach nonList es.badLists && same es.raises es.caught

def Rejections (es : Errors) :=
  FunctionCallVectors.Each (OuterFailure es.a es.b es.c) es.badTargets ∧
  FunctionCallVectors.Each InvalidArray es.badLists ∧
  LengthFailure es.raises ∧ same es.raises es.caught = true

theorem rejections {es} (ok : rejects es = true) : Rejections es := by
  obtain ⟨done,eq⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp done
  exact ⟨FunctionCallVectors.each (fun bad => blocked bad (triple ..)) first,
    FunctionCallVectors.each (fun bad => failed_list bad) second,failed_length _,eq⟩

end JsProof.Test262.FunctionApplyVectors
