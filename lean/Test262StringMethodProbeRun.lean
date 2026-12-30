import Test262StringMethodProbeObserve

set_option exponentiation.threshold 4096

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.StringMethodProbe
open Objects
open Values (Datum Text)
open JsProof.Test262.Properties (Method)
open PrimitiveHome (key)
open MethodFacts (fn functionBase desc value lengthKey)
open StringMethodArity (realm proto owns hit arity)
open JsProof.Test262.Properties (Statement Site Probed)

structure Program where
  name : String
  expected : Nat
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Lean.ToExpr

def Program.descriptor (p : Program) : Statement :=
  ⟨["String","prototype",p.name],"length",none,p.writable,p.enumerable,p.configurable⟩

def check (p : Program) : Bool :=
  match Properties.lookup table p.descriptor with
  | some ⟨m,.length⟩ =>
    decide (m.owner = ["String","prototype"]) && decide (m.key = p.name) &&
      decide (m.length = p.expected) && p.descriptor.check table
  | _ => false

def Verified (p : Program) :=
  ∃ m, m ∈ table ∧ m.owner = ["String","prototype"] ∧ m.key = p.name ∧
    m.length = p.expected ∧ Properties.Matches p.descriptor (MethodFacts.site m) ∧
    ∀ call : Calls Unit, Before m call ∧
      ∃ t, Probed call (heap m) 2 lengthKey (value m) (MethodFacts.site m).trial false t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next m found =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨owner,keyEq⟩,size⟩,normal⟩ := ok
    obtain ⟨site,same,mem,_,_,_,descriptor,run⟩ := (p.descriptor.check_iff table).mp normal
    have eq := Option.some.inj (same.symm.trans found)
    subst site
    refine ⟨m,mem,owner,keyEq,size,descriptor,fun call => ⟨before m call,?_⟩⟩
    exact run Unit call (heap m) 2 2 (fn m) (owns m {}).1 (owns m {}).2
  next => cases ok

end JsProof.Test262.StringMethodProbe
