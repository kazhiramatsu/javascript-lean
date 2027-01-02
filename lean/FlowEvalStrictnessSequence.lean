import FlowEvalStrictnessIncrement

/-!
Three cuts recover the intermediate globals. The terminal descriptors
follow from the initial count, the exact inner programs and determinism.
The plan does not ask for a target descriptor table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalStrictnessComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff globals functions lift_store
    readGlobal readGlobal_eq declare declare_eq overwrite overwrite_eq)
variable {s t u : State} {caller direct strict flag : Bool} {site : Site} {text : Text}
  {v : V} {c : EvalResult.Completion} {pos : Place}
open EvalStrictness (UnitBody readBody start reference throwMissing ctor errWorld afterBlock caught
    Increment Scenario)


open EvalStrictness (countWorld countAt)
variable {x y z : Increment}

def count (caller : Bool) (x y z : Increment) : Code State Unit :=
  setupCount.bind fun _ =>
    series caller [(x,.reserved,1),(y,.objectEnv,2),(z,.missing,3)]

theorem count_iff : Trace (count caller x y z) start () t ↔
    ∃ a b, Trace (advance caller x .reserved 1) (countWorld 0) () a ∧
      Trace (advance caller y .objectEnv 2) a () b ∧ Trace (advance caller z .missing 3) b () t := by
  rw [count,then_iff]
  constructor
  · rintro ⟨u,initial,steps⟩
    have eq := Option.some.inj ((store_trace.mp initial).symm.trans setupCount_eq)
    subst u
    obtain ⟨a,one,steps⟩ := then_iff.mp steps
    obtain ⟨b,two,steps⟩ := then_iff.mp steps
    obtain ⟨last,three,done⟩ := then_iff.mp steps
    obtain ⟨_,rfl⟩ := done_iff.mp done
    exact ⟨a,b,one,two,three⟩
  · rintro ⟨a,b,one,two,three⟩
    exact ⟨_,store_trace.mpr setupCount_eq,
      then_iff.mpr ⟨_,one,then_iff.mpr ⟨_,two,then_iff.mpr
        ⟨_,three,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩⟩

def Finished (s : State) :=
  countAt s 3 ∧ s.globals.own (key "static") = some (.fresh .undef) ∧
    s.globals.own (key "unresolvable") = some (.fresh (.primitive .null))

theorem count_run (caller : Bool) (h1 : x.hits .reserved 1)
    (h2 : y.hits .objectEnv 2) (h3 : z.hits .missing 3) :
    ∃ t, Trace (count caller x y z) start () t ∧ Finished t := by
  obtain ⟨a,b,c,r1,o1,r2,o2,r3,o3,rest⟩ := EvalStrictness.ordered h1 h2 h3 caller
  exact ⟨_,count_iff.mpr ⟨a,b,advance_iff.mpr ⟨h1,r1,o1⟩,
    advance_iff.mpr ⟨h2,r2,o2⟩,advance_iff.mpr ⟨h3,r3,o3⟩⟩,rest⟩

theorem count_exact (hit : Trace (count caller x y z) start () t) :
    x.hits .reserved 1 ∧ y.hits .objectEnv 2 ∧ z.hits .missing 3 ∧ Finished t := by
  obtain ⟨a,b,r1,r2,r3⟩ := count_iff.mp hit
  have one := (advance_iff.mp r1).1
  have two := (advance_iff.mp r2).1
  have three := (advance_iff.mp r3).1
  obtain ⟨_,run,finish⟩ := count_run caller one two three
  have eq := (AnnexEvalComposition.unique run hit).2
  exact ⟨one,two,three,eq ▸ finish⟩

theorem count_observed :
    (∃ t, Trace (count caller x y z) start () t) ↔
      EvalStrictness.Observed caller (.sequence x y z) := by
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨one,two,three,finish⟩ := count_exact hit
    obtain ⟨a,b,r1,r2,r3⟩ := count_iff.mp hit
    obtain ⟨_,i,h⟩ := advance_iff.mp r1
    obtain ⟨_,j,k⟩ := advance_iff.mp r2
    obtain ⟨_,l,m⟩ := advance_iff.mp r3
    exact ⟨one,two,three,a,b,t,i,h,j,k,l,m,finish⟩
  · rintro ⟨one,two,three,_⟩
    obtain ⟨t,hit,_⟩ := count_run caller one two three
    exact ⟨t,hit⟩

end JsProof.Test262.EvalStrictnessComposition
