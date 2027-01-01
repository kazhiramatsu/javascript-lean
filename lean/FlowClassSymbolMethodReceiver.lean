import FlowClassSymbolRegistryFile
import Test262SymbolMethod

/-! ThisSymbolValue tests the actual receiver slot. A proxy cannot
    reuse the target's slot. Getter calls preserve the original receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.SymbolMethod.MethodFlow
open SymbolPrototype
open SymbolRegistryScript (State V Output Fault)
open SymbolRegistryScript.RegistryFlow (Code Result expr expr_effect)
open Symbols (Pool Token)
open Flow.Linear (effect sequence fetch insist machine isolate effect_of_implements)
open Flow.Linear.Commands (receipt)

abbrev Internal := Flow.Linear.Code World
abbrev Answer := Objects.Completion Objects.Value

def call (pool : Pool) (m : Member) (x : Objects.Value) : Internal Answer :=
  .read fun h =>
    match unbox h x with
    | some i => .done (.normal (response pool i m))
    | none => .done .typeError

theorem call_effect (pool m x args h) :
    effect (call pool m x) h = some (SymbolPrototype.call pool h m x args,h) := by
  rw [call,effect,SymbolPrototype.call]
  cases unbox h x <;> rfl

theorem no_forward {s i} (empty : slot s i = none) (pool m) :
    Flow.Runs machine (call pool m (.object i)) s .typeError s := by
  rw [Flow.Linear.runs_iff,call_effect _ _ _ [],call_bad (no_forwarding empty)]

def getter (pool : Pool) : Flow.OrdinaryAccess.Dispatcher Slots Empty Empty :=
  fun f x _ => if f = Member.description.id then call pool .description x else .done .typeError

theorem dispatches (pool) :
    Flow.OrdinaryAccess.Dispatches machine (getter pool) (getterCall pool) := by
  intro f x args h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [getter,getterCall]
  by_cases ok : f = Member.description.id
  · rw [ite_eq_left ok,ite_eq_left ok,call_effect _ _ _ args]
  · rw [ite_eq_right ok,ite_eq_right ok]; rfl

def read (pool : Pool) (m : Member) (receiver : Objects.Value) : Internal Answer :=
  Flow.OrdinaryAccess.get (getter pool) wrapperId m.key receiver 2

theorem read_iff {pool m x h out t} :
    Flow.Runs machine (read pool m x) h out t ↔
      Objects.Get (getterCall pool) h wrapperId m.key x 2 (out,t) :=
  (Flow.OrdinaryAccess.get_iff (dispatches pool) ..).trans Objects.get_iff.symm

def inheritedCall (pool : Pool) (m : Member) (x : Objects.Value) : Internal Answer :=
  (read pool m x).bind fun result =>
  match m with
  | .description => .done result
  | _ => insist (decide (result = .normal (.object m.id))) (call pool m x)

theorem inherited_effect (pool i m x args) :
    effect (inheritedCall pool m x) (withBox i) =
      some (SymbolPrototype.call pool (withBox i) m x args,withBox i) := by
  rw [inheritedCall.eq_def,sequence]
  by_cases isGetter : m = Member.description
  · subst m
    rw [Flow.Linear.runs_iff.mp (read_iff.mpr (SymbolPrototype.getter i (getterCall pool) x))]
    rfl
  · rw [Flow.Linear.runs_iff.mp (read_iff.mpr (method_read i m isGetter (getterCall pool) x))]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases m with
    | description => cases isGetter rfl
    | _ =>
      dsimp only
      rw [insist,ite_eq_left (decide_eq_true rfl)]
      exact call_effect ..

end JsProof.Test262.SymbolMethod.MethodFlow
