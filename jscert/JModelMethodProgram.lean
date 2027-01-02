import JModelMethodAction
import FlowRun

/-!
Only the path chooses a binding. Read its exact length on the fresh
projection before running the action in place. Any client then sees
the final heap, including the observable absence after a deletion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.MethodProfile
open Objects Test262 MethodFacts
open Properties (Table Method)
open Constructors (Library Path)
open Flow (Runs)
open Flow.ObjectEffect (require require_iff)
open PropertyComposition (Code seq seq_iff Invocation)

variable {sys : Flow.System (Heap Unit) Invocation Unit}
  {table : Table} {path : Path} {alias : String} {h t : Heap Unit}
  {now : Values.Number} {start : Nat} {entry : Method} {call : Calls Unit}
variable {lib : Library} {helper : Bool} {p : MethodFacts.Program} {trial : ObjectId}
  {exp : Flow.Expansion (Heap Unit) Invocation Unit}

def Exact (m : Method) : Prop :=
  (Values.Number.ofNat m.length).finiteUnits = some (false,m.length*2^1074)

instance (m : Method) : Decidable (Exact m) := by unfold Exact; infer_instance

def program (lib : Library) (helper : Bool) (p : MethodFacts.Program)
    (call : Calls Unit) (trial : ObjectId) (now : Values.Number) (start : Nat) : Code Unit :=
  match resolve lib p with
  | none => .blocked "unknown built-in method"
  | some m => seq (require (decide (p.action.helper = helper) && decide (Exact m)))
      (.write (projection m) (seq (read call lengthKey 1 (value m))
        (perform (lib p.path.root) p.path m call trial now start p.action)))

theorem program_iff :
    Runs sys (program lib helper p call trial now start) h () t ↔
      p.action.helper = helper ∧ ∃ m, resolve lib p = some m ∧ Exact m ∧
        Runs sys (perform (lib p.path.root) p.path m call trial now start p.action)
          (projection m) () t := by
  rw [program]
  cases found : resolve lib p with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,_,bad,_⟩; cases bad
  | some m =>
    have first : Runs sys (read call lengthKey 1 (value m)) (projection m) () (projection m) :=
      read_iff.mpr (read_length (materialized m).1 (materialized m).2 call)
    constructor
    · intro run
      obtain ⟨u,guarded,run⟩ := seq_iff.mp run
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (require_iff.mp guarded).1
      obtain ⟨v,got,step⟩ := seq_iff.mp (Runs.write_iff.mp run)
      cases (Runs.deterministic got first).2
      exact ⟨of_decide_eq_true left,m,rfl,of_decide_eq_true right,step⟩
    · rintro ⟨left,_,eq,right,step⟩
      cases eq
      exact seq_iff.mpr ⟨h,require_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true left,decide_eq_true right⟩,rfl⟩,.write (seq_iff.mpr ⟨_,first,step⟩)⟩

def Projected (sys : Flow.System (Heap Unit) Invocation Unit)
    (lib : Library) (helper : Bool) (p : MethodFacts.Program) :=
  ∃ m, resolve lib p = some m ∧ ∀ call trial now start (s : Heap Unit),
    Runs sys (program lib helper p call trial now start) s () (after m p.action)

theorem projected : Verified lib helper p ↔ Projected sys lib helper p := by
  constructor
  · rintro ⟨yes,m,bound,_,_,_,exactLength,_,ok⟩
    have found : resolve lib p = some m := Constructors.lookup_iff.mpr bound
    refine ⟨m,found,fun call trial now start _ => program_iff.mpr
      ⟨yes,m,found,exactLength,execute ok call trial now start⟩⟩
  · rintro ⟨m,found,run⟩
    have bound := Constructors.lookup_iff.mp found
    obtain ⟨yes,n,eq,small,_⟩ := program_iff.mp (run refuse 0 .posZero 0 (projection m))
    cases Option.some.inj (eq.symm.trans found)
    obtain ⟨node,own⟩ := materialized m
    refine ⟨yes,m,bound,bound.member.1,node,own,small,read_length node own,
      observed (sys:=sys) ?_⟩
    intro call trial now start
    obtain ⟨_,_,eq,_,step⟩ := program_iff.mp (run call trial now start (projection m))
    cases Option.some.inj (eq.symm.trans found)
    exact step

end JsProof.JSCert.Registered.MethodProfile
