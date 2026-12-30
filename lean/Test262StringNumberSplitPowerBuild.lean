import Test262StringNumberSplitPowerRealm

/-! Resolve the numeric @@split path in each edition. In the older
edition a temporary wrapper can be allocated even when no hook is
present. The two executions keep their own heaps. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNumberSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitPower (Power)

open Strings.Protocol (Edition)
open StringSplitOrder (ops uint protocol Log)

def num (n : Number) := Objects.Value.primitive (.number n)

def request (i d : Nat) (n : Number) : Strings.Protocol.Input :=
  ⟨.split,.object i,num (.ofNat d),num n⟩

def split (ed : Edition) (i d : Nat) (limit : Number) (h : World) :
    Option (Log × List Text) := do
  let (.normal none,t) ← Strings.Protocol.run ed (protocol []) (request i d limit) h | none
  let (log,.normal xs) ← Strings.SplitOrder.run uint (ops []) t (.object i) (num (.ofNat d))
    (num limit) | none
  return (log,xs)

def Split (ed : Edition) (i d : Nat) (limit : Number) (h : World) (log : Log)
    (xs : List Text) :=
  ∃ t, Strings.Protocol.Executed ed (protocol []) (request i d limit) h (.normal none,t) ∧
    Strings.SplitOrder.Executed uint (ops []) t (.object i) (num (.ofNat d)) (num limit)
      log (.normal xs)

theorem split_ok (ok : split ed i d limit h = some (log,xs)) : Split ed i d limit h log xs := by
  obtain ⟨out,gate,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next t =>
    obtain ⟨answer,call,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next =>
      cases rest
      exact ⟨t,Strings.Protocol.run_iff.mp gate,Strings.SplitOrder.execute_iff.mp call⟩
    next => cases rest
  next => cases rest

end JsProof.Test262.StringNumberSplitPower
