import FlowEvalInheritedCount
import FlowLinearIsolate
import FlowAnnexIterationPull

/-!
An early rejection allocates SyntaxError before any dynamic body
execution. A strict assignment reaches execution and throws a different
error. In both cases inspect constructor through ordinary Get.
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

open EvalInherited (diagnose syntaxProto syntaxCtor)

def create : Code State V := .read fun s =>
  let (i,t) := s.functions.fresh .plain {prototype := some syntaxProto}
  .write {s with functions := t} (.done (.object i))

def early (site : Site) (text : Text) (why : Rejection) : Code State V :=
  require (site.strict false = true ∧ diagnose text = some why) create

theorem early_iff : Trace (early site text why) s v t ↔
    diagnose text = some why ∧ EvalInherited.failEarly site text s = some (v,t) := by
  rw [EvalInherited.failEarly_iff,early,Trace,Flow.VM.execution_iff,require_iff,runs_iff]
  have made : effect create s = some (fault s) := rfl
  rw [made,Option.some.injEq]
  exact ⟨fun ⟨⟨strict,read⟩,ok⟩ => ⟨read,strict,⟨why,read⟩,ok.symm⟩,
    fun ⟨read,strict,_,eq⟩ => ⟨⟨strict,read⟩,eq.symm⟩⟩

theorem indirect (caller : Bool) : ¬ Trace (early ⟨caller,false⟩ text why) s v t := by
  intro ran
  have ok := (early_iff.mp ran).2
  rw [EvalInherited.indirect_no_early] at ok
  cases ok

def constructorOf (v : V) : Code State V :=
  match v with
  | .object i => .read fun s =>
    (isolate s.functions.heap
      (AnnexIteration.read GeneratorMeta.poisonCall i (key "constructor") v 2)).bind fun
      | (.normal actual,_) => .done actual
      | _ => .blocked "constructor read failed"
  | _ => .blocked "expected error object"

theorem constructor_eq (v s) : effect (constructorOf v) s =
    (inherited v s).map fun actual => (actual,s) := by
  cases v with
  | object i =>
    rw [constructorOf,effect,sequence,isolate_eq,AnnexIteration.read_eq,inherited]
    cases Objects.get GeneratorMeta.poisonCall s.functions.heap i (key "constructor") (.object i) 2 with
    | none => rfl
    | some pair =>
      obtain ⟨c,h⟩ := pair
      cases c <;> rfl
  | _ => rfl

def checkError (v : V) (ctor : Nat) : Code State Unit :=
  (constructorOf v).bind fun actual => require (actual = .object ctor) (.done ())

theorem checkError_iff {ctor} : Trace (checkError v ctor) s () t ↔
    inherited v s = some (.object ctor) ∧ t = s := by
  rw [checkError,bind_iff]
  constructor
  · rintro ⟨x,m,read,ok⟩
    obtain ⟨rfl,endStep⟩ := required.mp ok
    cases (done_iff.mp endStep).2
    rw [Trace,trace_iff,constructor_eq] at read
    cases found : inherited v s <;> rw [found] at read <;> cases read
    exact ⟨rfl,rfl⟩
  · rintro ⟨read,rfl⟩
    refine ⟨.object ctor,_,?_,required.mpr ⟨rfl,done_iff.mpr ⟨rfl,rfl⟩⟩⟩
    rw [Trace,trace_iff,constructor_eq,read];rfl

end JsProof.Test262.EvalInheritedComposition
