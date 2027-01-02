import FlowGlobalTopDelete
import FlowClassDescriptorDefine

/-!
Define a Symbol.unscopables getter, then compare the ordinary
global environment with a with-environment over the same object.
Both reads find the data property. Only the latter calls the getter
and increments the existing global counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalTopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Objects.TopLevel (varProperty)
open GlobalTop (Store V context blank fixed absent global namedX)
open Directive (key number)
open FunctionNewComposition (read read_iff put put_iff)
open WithEvalComposition (resolve resolve_eq access access_eq)
variable {S : Type} {w u : Heap S} {i : ObjectId} {k : Key} {v : V}
  {strict : Bool} {mode : Option Bool} {p : Script} {h t : Store} {n : Nat}

open GlobalTop (watch count live val observedName installed)
open Objects.Compound.Env (Record)
open EvalBaseComposition (fresh)
open WithEvalComposition (load load_iff claim_iff)

def install : Code Store Unit :=
  (init absent 0 count (number 0)).bind fun _ =>
    (fresh {}).bind fun id =>
      (Flow.DescriptorEffect.apply .object 0 (.symbol 0) {getter := some (some id)}).bind fun result =>
        require (result = .normal (.object 0)) (.done ())

theorem installed_eq : store install blank = some installed := by
  rw [install,store_prefix (initialized ..)]
  rfl

def accessCount (strict withScope : Bool) : Code Store V :=
  let ref := Record.object 0 withScope
  (load (context strict "test262" watch) [ref] ref).bind fun actual =>
    require (actual = val) (read watch 0 count 2)

theorem access_eq_count {withScope : Bool} (ok : GlobalTop.Access strict withScope n) :
    Trace (accessCount strict withScope) (live 0) (number n) (live n) := by
  obtain ⟨found,cell,value⟩ := ok
  unfold accessCount
  refine bind_iff.mpr ⟨val,live n,load_iff.mpr ⟨live n,claim_iff.mpr
    (Objects.Compound.Env.resolve_iff.mp found),?_⟩,?_⟩
  · rw [Trace,trace_iff,access_eq];exact cell
  · rw [require,ite_eq_left rfl]; exact read_iff.mpr value

theorem only_with (strict withScope : Bool) :
    Trace (accessCount strict withScope) (live 0)
      (number (if withScope then 1 else 0)) (live (if withScope then 1 else 0)) ∧
    (withScope = true → Objects.GlobalVar.Assigned 0 watch strict (live 0) count
      (number 0) (number 1) (live 1)) := by
  have ok := GlobalTop.only_with strict withScope
  exact ⟨access_eq_count ok.1,ok.2⟩

def observe (strict withScope : Bool) : Code Store V :=
  install.bind fun _ => (put watch 0 observedName val 2).bind fun _ => accessCount strict withScope

theorem observe_iff {withScope : Bool} :
    Trace (observe strict withScope) blank v t ↔
      v = number (if withScope then 1 else 0) ∧ t = live (if withScope then 1 else 0) := by
  have inserted := store_trace.mp (put_iff.mpr (GlobalTop.visible strict).2.2.1)
  rw [Trace,trace_iff,observe,resume,installed_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [resume,inserted]
  dsimp only [Bind.bind,Option.bind]
  rw [trace_iff.mp (only_with strict withScope).1,Option.some.injEq,Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

end JsProof.Test262.GlobalTopComposition
