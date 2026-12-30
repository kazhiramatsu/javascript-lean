import Test262GlobalTopBase
import ObjectGlobalVarWrite
import Test262CompletionFlowSwitch

/-!
Separate the global object's ordinary environment record from the same object used by with. Count getter calls in the real var property. Track a fresh ReferenceError at each unsuccessful strict read, with a scoped function allocated between them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalTop
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)

def count := key "callCount"
def observedName := key "test262"
def ready (n : Nat) := ({} : Object).put count (varProperty (number n))
def getter (n : Nat) := (ready n).put (.symbol 0) (.accessor (some 1) none false false)
def installed : Store := ⟨[getter 0,{}],()⟩
def val := Objects.Value.primitive (.flag true)
def live (n : Nat) : Store := ⟨[(getter n).put observedName (rw val),{}],()⟩

def watch : Calls Unit
  | 1,.object 0,[],h =>
    match GlobalVar.write 0 h count (number 0) (number 1) with
    | some t => (.normal .undef,t)
    | none => (.typeError,h)
  | _,_,_,h => (.typeError,h)

def Access (strict : Bool) (withScope : Bool) (n : Nat) :=
  let c := context strict "test262" watch
  let record := Compound.Env.Record.object 0 withScope
  Compound.Env.resolve c (live 0) [record] = some (.normal (some record),live n) ∧
  Compound.Env.read c (live n) (some record) = some (.normal (record,val),live n) ∧
  Get watch (live n) 0 count (.object 0) 2 (.normal (number n),live n)

def Visibility (strict : Bool) :=
  Initialized strict count (number 0) ∧
  Properties.Applied (ready 0) (.symbol 0) {getter := some (some 1)} (getter 0) ∧
  Objects.Set watch installed 0 observedName val (global strict) 2 (.normal true,live 0) ∧
  Access strict false 0

theorem visible (strict : Bool) : Visibility strict :=
  ⟨initialized ..,Properties.define_iff.mp rfl,set_iff.mpr rfl,rfl,rfl,get_iff.mpr rfl⟩

theorem only_with (strict : Bool) (w : Bool) :
    Access strict w (if w then 1 else 0) ∧
    (w = true → GlobalVar.Assigned 0 watch strict (live 0) count (number 0) (number 1) (live 1)) := by
  cases w
  · exact ⟨(visible strict).2.2.2,fun h => Bool.noConfusion h⟩
  · exact ⟨⟨rfl,rfl,get_iff.mpr rfl⟩,fun _ => GlobalVar.assigned _ rfl _⟩

theorem exact_count {strict w n} (seen : Access strict w n) :
    number n = number (if w then 1 else 0) := by
  have step := (only_with strict w).1
  have stores := (congrArg Prod.snd (Option.some.inj (seen.1.symm.trans step.1)))
  have descriptor := congrArg (fun h => own h count) stores
  change some (varProperty (number n)) = some (varProperty (number _)) at descriptor
  exact (Descriptor.data.inj (Option.some.inj descriptor)).1

inductive Region where
  | block | branch (fallback : Bool)
  deriving Repr, Lean.ToExpr

def enters : Region → Prop
  | .block => True
  | .branch d =>
    let item : Completions.Flow.Clause String := (if d then none else some (.num 1),"f")
    Completions.Flow.chooseCases (.num 1) [item] = [item]

def afterBefore : Store := ⟨[{},{}],()⟩
def afterBlock : Store := ⟨[{},{},{}],()⟩

def scope (e : Env) (k : Key) (fn : V) : Option (Env × Env) := do
  let reserved ← e.declare (.script true) k .mutable
  let inner ← reserved.initialize k fn
  return (inner,e)

theorem restore (e : Env) (k : Key) (fresh : TopLevel.find k e.locals = none)
    (fn : V) :
    ∃ inner, scope e k fn = some (inner,e) ∧ inner.read (.script true) k = some fn ∧
      inner.target = e.target := by
  let reserve := e.push k ⟨none,true⟩
  have decl : e.declare (.script true) k .mutable = some reserve := by
    unfold Env.declare
    rw [fresh]
    rfl
  unfold scope
  rw [decl]
  refine ⟨reserve.push k ⟨some fn,true⟩,?_,TopLevel.read_head ..,rfl⟩
  change (reserve.initialize k fn).bind (fun inner => some (inner,e)) = _
  rw [show reserve.initialize k fn = some (reserve.push k ⟨some fn,true⟩) from
    TopLevel.initialize_head ..]
  rfl

def Scoped (zone : Region) :=
  missing true "f" blank ∧
  enters zone ∧
  afterBlock.nodes = afterBefore.nodes ++ [{ properties := [] }] ∧
  (∃ inner, scope ⟨{},[]⟩ (key "f") (.object afterBefore.nodes.length) =
      some (inner,⟨{},[]⟩) ∧
      inner.read (.script true) (key "f") = some (.object 2) ∧
      inner.target = ({ properties := [] } : Object)) ∧
  missing true "f" afterBlock

theorem strictBlock (zone : Region) : Scoped zone := by
  refine ⟨⟨rfl,rfl⟩,?_,rfl,restore _ _ rfl _,rfl,rfl⟩
  cases zone with
  | block => trivial
  | branch d => cases d <;> rfl

end JsProof.Test262.GlobalTop
