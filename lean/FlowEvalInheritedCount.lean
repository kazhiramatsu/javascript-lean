import FlowEvalStrictnessSequence
import Test262EvalInherited

/-!
Pass the actual direct site to each parsed increment. The count
assertion observes the updated store after each call, and all three
effects compose on a single script state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalInheritedComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Values (Text)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Increment Before countWorld readBody inherited)
open EvalStrictnessComposition (invoke invoke_iff required observe observe_iff setupCount setupCount_eq)
open EvalInherited (directStrict directSloppy Rejection initial fault firstError secondError lastError)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
variable {s t u : State} {site : Site} {v : V} {text : Text} {why : Rejection}
  {strict : Bool} {p : EvalInherited.Program}

variable {x y z : Increment}

def advance (site : Site) (item : Increment) (first : Before) (n : Nat) : Code State Unit :=
  (invoke site item.text).bind fun pair =>
    require (pair = (⟨false,.count first⟩,.normal (num n)) ∧ item.expected = n) (observe item)

theorem advance_iff {first n} :
    Trace (advance site x first n) s () t ↔
      x.hits first n ∧ EvalStrictness.invoke site x.text s = some (.normal (num n),t) ∧
      x.observed t = some true := by
  rw [advance,bind_iff]
  constructor
  · rintro ⟨pair,u,call,guarded⟩
    obtain ⟨⟨rfl,expected⟩,observed⟩ := required.mp guarded
    obtain ⟨saw,rfl⟩ := observe_iff.mp observed
    obtain ⟨read,invoked⟩ := invoke_iff.mp call
    exact ⟨⟨read,expected⟩,invoked,saw⟩
  · rintro ⟨⟨read,expected⟩,invoked,saw⟩
    exact ⟨_,_,invoke_iff.mpr ⟨read,invoked⟩,
      required.mpr ⟨⟨rfl,expected⟩,observe_iff.mpr ⟨saw,rfl⟩⟩⟩

theorem indirect_iff {caller first n} :
    Trace (advance ⟨caller,false⟩ x first n) s () t ↔
      Trace (EvalStrictnessComposition.advance caller x first n) s () t :=
  advance_iff.trans EvalStrictnessComposition.advance_iff.symm

def count (x y z : Increment) : Code State Unit :=
  setupCount.bind fun _ =>
  (advance directSloppy x .reserved 1).bind fun _ =>
  (advance directSloppy y .objectEnv 2).bind fun _ =>
    advance directSloppy z .missing 3

theorem count_iff : Trace (count x y z) EvalStrictness.start () t ↔
    ∃ a b, Trace (advance directSloppy x .reserved 1) (countWorld 0) () a ∧
      Trace (advance directSloppy y .objectEnv 2) a () b ∧
      Trace (advance directSloppy z .missing 3) b () t := by
  have first : Trace setupCount EvalStrictness.start () (countWorld 0) :=
    store_trace.mpr setupCount_eq
  constructor
  · intro run
    obtain ⟨_,start,tail⟩ := then_iff.mp run
    cases (unique start first).2
    obtain ⟨_,one,tail⟩ := then_iff.mp tail
    obtain ⟨_,two,three⟩ := then_iff.mp tail
    exact ⟨_,_,one,two,three⟩
  · rintro ⟨a,b,one,two,three⟩
    exact then_iff.mpr ⟨_,first,then_iff.mpr ⟨a,one,then_iff.mpr ⟨b,two,three⟩⟩⟩

theorem counted (one : x.hits .reserved 1) (two : y.hits .objectEnv 2)
    (three : z.hits .missing 3) :
    ∃ t, Trace (count x y z) EvalStrictness.start () t ∧ EvalStrictnessComposition.Finished t := by
  obtain ⟨a,b,c,r1,o1,r2,o2,r3,o3,rest⟩ := EvalInherited.countEffects one two three
  exact ⟨c,count_iff.mpr ⟨a,b,advance_iff.mpr ⟨one,r1,o1⟩,
    advance_iff.mpr ⟨two,r2,o2⟩,advance_iff.mpr ⟨three,r3,o3⟩⟩,rest⟩

theorem exact_count (ok : Trace (count x y z) EvalStrictness.start () t) :
    x.hits .reserved 1 ∧ y.hits .objectEnv 2 ∧ z.hits .missing 3 ∧
      EvalStrictnessComposition.Finished t := by
  obtain ⟨_,_,a,b,c⟩ := count_iff.mp ok
  have one := (advance_iff.mp a).1
  have two := (advance_iff.mp b).1
  have three := (advance_iff.mp c).1
  obtain ⟨_,ran,last⟩ := counted one two three
  exact ⟨one,two,three,(unique ran ok).2 ▸ last⟩

end JsProof.Test262.EvalInheritedComposition
