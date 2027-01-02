import JModelPowerTableTrial
import JModelCounted

/-!
Run nested counters in source order, resetting each inner counter
on entry. The code works for arbitrary nesting depth. A successful run
checks a nonempty collection of tuples and exposes every computed result.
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

def nest (q : Trial) : List OperatorTable.Loop → Counters → Code Store Unit
  | [],c => (trial q c).bind fun _ => .done ()
  | l::rest,c => (query fun s => l.bound s c).bind fun n =>
    Counted.visits (fun i => nest q rest ((l.index,i)::c)) 0 n

theorem nest_iff :
    Flow.Runs machine (nest q ls c) s () t ↔ OperatorTable.Runs s q ls c ∧ s = t := by
  induction ls generalizing c t with
  | nil =>
    rw [nest,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨n,_,run,done⟩
      obtain ⟨x,y,a,b,num,ok,rfl⟩ := trial_iff.mp run
      exact ⟨.leaf ⟨x,y,n,a,b,num,ok⟩,(Flow.Runs.done_iff.mp done).2⟩
    · rintro ⟨h,rfl⟩
      cases h with
      | leaf pass =>
        obtain ⟨x,y,n,a,b,num,ok⟩ := pass
        exact ⟨n,s,trial_iff.mpr ⟨x,y,a,b,num,ok,rfl⟩,.done⟩
  | cons l ls ih =>
    rw [nest,Flow.Runs.bind_iff]
    have each (n : Nat) :
        Flow.Runs machine (Counted.visits (fun i => nest q ls ((l.index,i)::c)) 0 n) s () t ↔
          (∀ i, i < n → OperatorTable.Runs s q ls ((l.index,i)::c)) ∧ s = t :=
      Counted.stable (fun {_ _} => ih)
    constructor
    · rintro ⟨n,_,read,run⟩
      obtain ⟨bound,rfl⟩ := query_iff.mp read
      obtain ⟨all,eq⟩ := (each n).mp run
      exact ⟨.loop bound all,eq⟩
    · rintro ⟨h,eq⟩
      cases h with
      | loop bound all => exact ⟨_,s,query_iff.mpr ⟨bound,rfl⟩,(each _).mpr ⟨all,eq⟩⟩

theorem nonempty (ran : Flow.Runs machine (nest q ls c) s () t) :
    ∃ path, Path s ls c path := (nest_iff.mp ran).1.nonempty

theorem at_path (ran : Flow.Runs machine (nest q ls c) s () t) (path : Path s ls c d) :
    ∃ n, Flow.Runs machine (trial q d) s n t := by
  obtain ⟨runs,eq⟩ := nest_iff.mp ran
  obtain ⟨x,y,n,a,b,num,ok⟩ := runs.at_path path
  exact ⟨n,trial_iff.mpr ⟨x,y,a,b,num,ok,eq⟩⟩

theorem no_approximation (ran : Flow.Runs machine (nest q ls c) s () t)
    (path : Path s ls c d) {x y : Number}
    (a : q.base.get s d = some x) (b : q.exponent.get s d = some y) :
    ¬ NumberExponent.Approximation x y :=
  Trial.fixed ((nest_iff.mp ran).1.at_path path) a b

end JsProof.JSCert.Registered.PowerTable
