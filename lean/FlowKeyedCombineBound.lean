import FlowKeyedCombineObserve

/-!
The original parser's executable spread check chooses 132 as the local
budget for both expressions. Keep that bound independent of the unbounded
relational semantics, even when the arguments use different method paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedCombineComposition
open Values Objects Flow.Linear KeyedCombine
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedCombine.State} {i j : ObjectId} {v : V} {n : Native}
  {c : Call} {e : KeyedCombine.Expr} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedCombine.Program} {strict helpers : Bool}


open GeneratorMeta (unpack repack)
variable {test expected : KeyedCombine.Expr}

theorem compare_checked :
    Trace (comparePlan 132 test expected) s () t ↔
      KeyedCombine.compare s test expected = some t := by
  rw [compare_iff]
  constructor
  · rintro ⟨i,mid,vs,a,u,b,first,spread,dense,other,l,r⟩
    rw [Trace,trace_iff,value_eq] at first other
    exact repack first (repack (spread_iff.mpr spread) (repack dense (repack other
      (repack (reads_iff.mpr l) (repack (reads_iff.mpr r) rfl)))))
  · intro ok
    obtain ⟨⟨receiver,_⟩,first,ok⟩ := unpack ok
    cases receiver <;> try contradiction
    obtain ⟨_,spread,ok⟩ := unpack ok
    obtain ⟨⟨a,_⟩,actual,ok⟩ := unpack ok
    cases a <;> try contradiction
    obtain ⟨⟨b,_⟩,target,ok⟩ := unpack ok
    cases b <;> try contradiction
    obtain ⟨_,left,ok⟩ := unpack ok
    obtain ⟨_,right,done⟩ := unpack ok
    cases done
    refine ⟨_,_,_,_,_,_,?_,spread_iff.mp spread,actual,?_,reads_iff.mp left,
      reads_iff.mp right⟩
    · rw [Trace,trace_iff,value_eq];exact first
    · rw [Trace,trace_iff,value_eq];exact target

theorem compare_eq (test expected : KeyedCombine.Expr) (s : KeyedCombine.State) :
    store (comparePlan 132 test expected) s = KeyedCombine.compare s test expected := by
  cases h : KeyedCombine.compare s test expected with
  | some t => exact store_trace.mp (compare_checked.mpr h)
  | none =>
    cases ran : store (comparePlan 132 test expected) s with
    | none => rfl
    | some t => cases h.symm.trans (compare_checked.mp (store_trace.mpr ran))

end JsProof.Test262.KeyedCombineComposition
