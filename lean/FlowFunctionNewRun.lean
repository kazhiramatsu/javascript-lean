import FlowFunctionNewHelper

/-!
Keep a plain heap and a descriptor-script heap as separate components.
Each source program works in exactly one component and sees no names
from the other. Retaining both stores allows subsequent probes to run
without storing a candidate final heap as an input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNewComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionNew (Form Store Reading Mode string)
variable {S : Type} {h t u : Heap S} {call : Calls S} {i j : ObjectId}
  {x y : V} {mode : Mode} {p : FunctionNew.Program}
open FunctionNew (start prepared born factory)
open FunctionNew.Run (typeName present)
open EvalBaseComposition (construct construct_iff)
open FunctionNew.Accessor (State Where Memory withBoth expect fields ready afterProbe final)
variable {hooks : Calls State} {where_ : Where}

abbrev World := Store × Memory

def plain : Projection Store World :=
  projection Prod.fst (fun pair t => (t,pair.2)) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
def property : Projection Memory World :=
  projection Prod.snd (fun pair t => (pair.1,t)) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def run (call : Calls Unit) (hooks : Calls State) : FunctionNew.Program → Code World Answers
  | .inheritField f x _ => plain.lift id (inheritField call f (string x))
  | .noncallable x _ => plain.lift id (noncallable call (string x))
  | .fallback _ n _ => plain.lift id (fallback call n)
  | .method _ s => plain.lift id (method call (string s))
  | .created _ => plain.lift id (created call)
  | .arity .. => plain.lift id (arity call)
  | .metadata f _ => plain.lift id (metadata call f)
  | .lineage => plain.lift id parents
  | .constructor .. => property.lift id (constructorCase hooks)
  | .prototype n .. => property.lift id (prototypeCase hooks n)

def initial : World := (start,base)

def post : FunctionNew.Program → World
  | .inheritField f x _ => (born f (string x),base)
  | .noncallable x _ => (born .declaration (string x),base)
  | .fallback _ n _ => (FunctionNew.fromRoot (num n),base)
  | .method _ s => (FunctionNew.device (string s),base)
  | .created _ => (prepared "__func",base)
  | .arity .. => ((FunctionNew.ordinary (prepared "__func") "__gunc" 3).2,base)
  | .metadata f _ => (prepared f.localName,base)
  | .lineage => ((FunctionNew.ordinary (prepared "__func") "__gunc" 0).2,base)
  | .constructor .. => (start,final .constructor)
  | .prototype .. => (start,final .prototype)

theorem plain_eq {a : Code Store Answers} {xs t}
    (ok : effect a start = some (xs,t)) :
    effect (plain.lift id a) initial = some (xs,(t,base)) := by
  rw [lift_eq]
  change (effect a start).map _ = _
  rw [ok];rfl

theorem property_eq {a : Code Memory Answers} {xs t}
    (ok : effect a base = some (xs,t)) :
    effect (property.lift id a) initial = some (xs,(start,t)) := by
  rw [lift_eq]
  change (effect a base).map _ = _
  rw [ok];rfl

theorem execute (p call hooks) :
    effect (run call hooks p) initial = some (p.actual,post p) := by
  cases p with
  | inheritField => exact plain_eq (inherited ..)
  | noncallable => exact plain_eq (rejected ..)
  | fallback => exact plain_eq (fallback_eq ..)
  | method => exact plain_eq (method_eq ..)
  | created => exact plain_eq (created_eq ..)
  | arity => exact plain_eq (arity_eq ..)
  | metadata => exact plain_eq (meta_eq ..)
  | lineage => exact plain_eq parents_eq
  | constructor => exact property_eq (constructor_eq ..)
  | prototype => exact property_eq (prototype_eq ..)

variable {callbacks : Calls Unit} {out : Answers} {z : World}

theorem run_iff : Trace (run callbacks hooks p) initial out z ↔
    FunctionNew.Run.execute callbacks hooks p = some out ∧ z = post p := by
  rw [Trace,trace_iff,execute,FunctionNew.Run.outputs,Option.some.injEq,Prod.mk.injEq,
    Option.some.injEq]
  exact and_congr Iff.rfl eq_comm

theorem subsequent {A : Type} {next : Answers → Code World A} {v : A} :
    Trace ((run callbacks hooks p).bind next) initial v z ↔ Trace (next p.actual) (post p) v z := by
  rw [Trace,trace_iff,sequence,execute,Trace,trace_iff]; rfl

end JsProof.Test262.FunctionNewComposition
