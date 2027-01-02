import JModelPowerTableSetup

/-!
A trial evaluates operands from left to right and returns the actual
power before discarding it. Message reads, SameValue, strict equality
and unsupported approximations remain distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PowerTable
open Test262 Test262.OperatorTable
open Values (Number)
open Flow.Linear (machine Code fetch require require_iff)
variable {s t : Store} {c d : Counters} {a : Setup} {q : Trial}
  {ls : List OperatorTable.Loop} {p : OperatorTable.Program} {strict : Bool} {src : String}

def query {A : Type} (f : Store → Option A) : Code Store A :=
  .read fun s => fetch (f s) .done

theorem query_iff {A : Type} {f : Store → Option A} {v : A} :
    Flow.Runs machine (query f) s v t ↔ f s = some v ∧ s = t := by
  rw [query,Flow.Runs.read_iff]
  cases f s with
  | none => exact ⟨(fun h => by cases h),fun h => nomatch h.1⟩
  | some w =>
    rw [fetch,Flow.Runs.done_iff]
    exact and_congr_left fun _ => ⟨congrArg some,Option.some.inj⟩

def trial (q : Trial) (c : Counters) : Code Store Number :=
  (query fun s => q.base.get s c).bind fun x =>
  (query fun s => q.exponent.get s c).bind fun y =>
  (query fun _ => NumberExponent.run x y).bind fun n =>
  .read fun s => require (q.goal.check s c n q.expected) (.done n)

theorem trial_iff {n : Number} :
    Flow.Runs machine (trial q c) s n t ↔
      ∃ x y, q.base.get s c = some x ∧ q.exponent.get s c = some y ∧
        NumberExponent.run x y = some n ∧ q.goal.Holds s c n q.expected ∧ s = t := by
  rw [trial,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨x,_,base,tail⟩
    obtain ⟨first,rfl⟩ := query_iff.mp base
    obtain ⟨y,_,exp,more⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨second,rfl⟩ := query_iff.mp exp
    obtain ⟨v,_,power,observed⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨actual,rfl⟩ := query_iff.mp power
    rw [Flow.Runs.read_iff,require_iff,Flow.Runs.done_iff] at observed
    obtain ⟨goal,rfl,eq⟩ := observed
    exact ⟨x,y,first,second,actual,Goal.iff_holds.mp goal,eq⟩
  · rintro ⟨x,y,first,second,actual,ok,rfl⟩
    refine ⟨x,s,query_iff.mpr ⟨first,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨y,s,query_iff.mpr ⟨second,rfl⟩,Flow.Runs.bind_iff.mpr
        ⟨n,s,query_iff.mpr ⟨actual,rfl⟩,?_⟩⟩⟩
    exact Flow.Runs.read_iff.mpr (require_iff.mpr ⟨Goal.iff_holds.mpr ok,.done⟩)

theorem exact_power {n : Number} (r : Flow.Runs machine (trial q c) s n t) :
    ∃ x y, q.base.get s c = some x ∧ q.exponent.get s c = some y ∧
      ¬ NumberExponent.Approximation x y ∧ NumberExponent.run x y = some n ∧
      q.goal.Holds s c n q.expected := by
  obtain ⟨x,y,a,b,num,ok,_⟩ := trial_iff.mp r
  exact ⟨x,y,a,b,Trial.fixed ⟨x,y,n,a,b,num,ok⟩ a b,num,ok⟩

end JsProof.JSCert.Registered.PowerTable
