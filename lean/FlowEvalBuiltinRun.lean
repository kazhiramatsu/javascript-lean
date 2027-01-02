import FlowEvalBuiltinFault
import FlowEvalBuiltinProbe
import FlowEvalBuiltinKeys

/-!
One execution per program, instantiated with arbitrary call dispatch,
iteration body and constructor callback. All successful paths end at
the computed post-state, even for deletion and caught exceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalBuiltinComposition
open Flow.Linear
open AnnexEvalComposition (Trace then_iff bind_iff done_iff unique)
open Objects (Calls ObjectId Key Heap)
open Values (Text)
open GeneratorMeta (V Store num key ascii)
open EvalBuiltin (evalId lengthKey prototypeKey lengthDescriptor builtin world initial saved scopeHeap
  shortened Profile success trial)
variable {h t u : Store} {call : Calls Unit} {i : ObjectId} {k : Key}
  {v : V} {strict : Bool} {profile : Profile} {p : EvalBuiltin.Program}

abbrev Body := Flow.ForInLoop.Actions Unit

def run (call : Calls Unit) (build : Build) (body : Body) (strict : Bool) :
    EvalBuiltin.Program → Action
  | .enumerable attr final => require (attr = false ∧ final = true) (keys call body)
  | .deletion before after => deletion call strict before after
  | .readonly => probe call
  | .arity n => read call evalId lengthKey 1 (num n)
  | .cannotConstruct yes => caughtError build yes
  | .absentPrototype => read call evalId prototypeKey 3 .undef
  | .invalidPrivate src => privateEval src

def post : EvalBuiltin.Program → Store
  | .enumerable .. => saved "result" success
  | .deletion .. => shortened
  | .readonly => saved "x" (num 1)
  | .cannotConstruct .. => EvalBuiltin.caught.2
  | .invalidPrivate .. => EvalBuiltin.localObject.2
  | _ => initial

theorem state_iff {body build} : Trace (run call build body strict p) initial () t ↔
    p.checks ∧ t = post p := by
  cases p with
  | enumerable attr final =>
    rw [run,guard_iff,keys_iff]
    exact ⟨fun ok => ⟨ok.1,ok.2.2⟩,fun ok => ⟨ok.1,EvalBuiltin.enumerable call,ok.2⟩⟩
  | deletion before after =>
    rw [run,deletion_iff]
    exact and_assoc.symm
  | readonly =>
    rw [run,probed_iff]
    exact ⟨fun ok => ⟨True.intro,ok.2⟩,fun ok => ⟨EvalBuiltin.probed call,ok.2⟩⟩
  | arity n =>
    rw [run,read_iff]
    constructor
    · intro read
      obtain ⟨eq,state⟩ := Prod.mk.inj (read.deterministic (EvalBuiltin.length call))
      exact ⟨Objects.Completion.normal.inj eq,state⟩
    · rintro ⟨eq,rfl⟩
      change num n = num 1 at eq
      rw [eq]
      exact EvalBuiltin.length call
  | cannotConstruct yes => exact catch_iff
  | absentPrototype =>
    rw [run,read_iff]
    exact ⟨fun read =>
      ⟨True.intro,(Prod.mk.inj (read.deterministic (EvalBuiltin.no_prototype call))).2⟩,
      fun ⟨_,eq⟩ => eq.symm ▸ EvalBuiltin.no_prototype call⟩
  | invalidPrivate => exact private_iff

theorem run_iff {body build} : Trace (run call build body strict p) initial () t ↔
    EvalBuiltin.Observed strict p ∧ t = post p := by
  rw [state_iff,EvalBuiltin.checked_iff strict]

def Runs (profile : Profile) (strict : Bool) (p : EvalBuiltin.Program) :=
  p.profile = profile ∧ ∀ call build body, ∃ t, Trace (run call build body strict p) initial () t

theorem runs_iff : Runs profile strict p ↔ EvalBuiltin.Runs profile strict p := by
  apply and_congr_right
  intro _
  constructor
  · intro ran
    obtain ⟨_,proof⟩ := ran EvalBuiltin.idle (fun _ _ _ _ => none)
      (fun _ => .blocked "unexpected iteration")
    exact (run_iff.mp proof).1
  · exact fun obs _ _ _ => ⟨_,run_iff.mpr ⟨obs,rfl⟩⟩

end JsProof.Test262.EvalBuiltinComposition
