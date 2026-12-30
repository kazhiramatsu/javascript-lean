import Test262StringGetMethodAction

/-! Check the complete first loop followed by the second loop in the
resulting heap. The sole lexical binding denotes the current value
for one assertion. No closure escapes its synchronous invocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringGetMethod
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method)
open SpeciesMeta (Family World root base fnProto symbol sees seen)
open PrimitiveHome (key)
open Symbols (Constant)
open Values (Text Datum Number)
open Objects.Strings

def loop (p : Program) (fail : Bool) (h : World) (items : List Element) : Option World := do
  let (vs,t) ← values h items
  let w ← cursor t vs
  Indexed.walk RegExpReceiver.ops (action p fail) vs w

def Loop (p : Program) (fail : Bool) (h : World) (items : List Element) (t : World) :=
  ∃ vs u w, Evaluated h items vs u ∧ Iterates u vs w ∧
    Indexed.Walk RegExpReceiver.ops (Assertion p fail) vs w t

theorem looped {p : Program} (small : allowed p.subject = true)
    (good : Compared p.subject p.query p.expected) (ok : loop p fail h items = some t) :
    Loop p fail h items t := by
  obtain ⟨⟨vs,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,first,rest⟩ := Assign.bind_some_iff.mp rest
  exact ⟨vs,u,w,evaluated made,iterates first,
    Indexed.walked (fun step => assertion small good step) rest⟩

def run (p : Program) := do
  let t ← loop p false RegExpReceiver.initial p.normal
  loop p true t p.errors

def check (kind : Helper) (p : Program) :=
  decide (helper p.expected = kind) &&
    allowed p.subject && allowed p.probe && allowed p.query &&
    compare p.subject p.query p.expected && (run p).isSome

structure Verified (kind : Helper) (p : Program) : Prop where
  harness : helper p.expected = kind
  valid : allowed p.subject = true ∧ allowed p.probe = true ∧ allowed p.query = true
  fallback : Compared p.subject p.query p.expected
  both : ∃ t u, Loop p false RegExpReceiver.initial p.normal t ∧ Loop p true t p.errors u

theorem verified (ok : check kind p = true) : Verified kind p := by
  obtain ⟨a,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,ok⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨c,well⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨d,test⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨who,small⟩ := Bool.and_eq_true_iff.mp d
  have good := compared small well ok
  refine ⟨of_decide_eq_true who,⟨small,test,well⟩,good,?_⟩
  cases result : run p with
  | none => rw [result] at ran; cases ran
  | some u =>
    obtain ⟨t,first,second⟩ := Assign.bind_some_iff.mp result
    exact ⟨t,u,looped small good first,looped small good second⟩

end JsProof.Test262.StringGetMethod
