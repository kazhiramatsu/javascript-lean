import Test262SmFieldBindingRead

/-!
The mutable outer binding has a TDZ, then holds the class, then null. The lexical class name is ready before any initializer. It shadows the outer binding even for a delayed read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFieldBinding
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

-- Each block has exactly one class and an outer let/class declaration.
-- Anonymous name inference supplies a display name, not a lexical binding.
inductive Phase where | pending | bound | cleared
  deriving DecidableEq, Lean.ToExpr

structure Frame where
  outer : String
  binding : Option String
  ctor : Nat
  phase : Phase

def Frame.env (s : Frame) : ClassBindings.State :=
  let initial := (ClassBindings.State.fresh {} s.binding).initialize
  match s.phase with
  | .pending => initial
  | .bound => initial.put s.outer .constructor
  | .cleared => (initial.put s.outer .constructor).put s.outer (.scalar .null)

def read (s : Frame) (x : String) : Option EvalResult.Completion :=
  if s.env.captured .inside x then some (.normal (.object s.ctor))
  else if x = s.outer then
    match s.phase with
    | .pending => some (.thrown (.object HarnessSelf.initial.nodes.length))
    | .bound => some (.normal (.object s.ctor))
    | .cleared => some (.normal (.primitive .null))
  else none

theorem ready (s : Frame) : s.env.ready = true ∧ s.env.inner = s.binding := by
  cases s with | mk a b c p => cases p <;> exact ⟨rfl,rfl⟩

theorem inner {s : Frame} {x} (named : s.binding = some x) (value : Values.Datum) :
    read s x = some (.normal (.object s.ctor)) ∧
    (ClassBindings.Closure.mk .inside (.read x)).invoke s.env = some (.value .constructor,s.env) ∧
    (ClassBindings.Closure.mk .inside (.write x value)).invoke s.env = some (.typeError,s.env) := by
  have name := (ready s).2.trans named
  exact ⟨by rw [read,ClassBindings.class_name name];rfl,immutable name (ready s).1 value⟩

theorem reassign (outer : String) (name : Option String) (i : Nat) :
    let s := Frame.mk outer name i .bound
    let t := Frame.mk outer name i .cleared
    s.env.set .outside outer (.scalar .null) = some (.value (.scalar .undef),t.env) ∧
    t.env.get .outside outer = some (.value (.scalar .null)) := by
  let e := (ClassBindings.State.fresh {} name).initialize
  have a : (e.put outer .constructor).captured .outside outer = false := rfl
  have b : ((e.put outer .constructor).put outer (.scalar .null)).captured .outside outer = false := rfl
  change (e.put outer .constructor).set .outside outer _ = _ ∧
    ((e.put outer .constructor).put outer (.scalar .null)).get .outside outer = _
  constructor
  · rw [ClassBindings.State.set,a,ClassBindings.State.bind,e.here];rfl
  · rw [ClassBindings.State.get,b,(e.put outer .constructor).here];rfl

theorem local_alias (x : String) (i : Nat) :
    read ⟨x,some x,i,.pending⟩ x = some (.normal (.object i)) ∧
    read ⟨x,some x,i,.bound⟩ x = some (.normal (.object i)) ∧
    read ⟨x,some x,i,.cleared⟩ x = some (.normal (.object i)) :=
  ⟨(inner rfl .null).1,(inner rfl .null).1,(inner rfl .null).1⟩

theorem inferred (x : String) (i : Nat) :
    read ⟨x,none,i,.pending⟩ x = some (.thrown (.object HarnessSelf.initial.nodes.length)) ∧
    read ⟨x,none,i,.bound⟩ x = some (.normal (.object i)) ∧
    read ⟨x,none,i,.cleared⟩ x = some (.normal (.primitive .null)) := by
  have eq : x = x := rfl
  exact ⟨by rw [read,ite_eq_right (by intro h; cases h),ite_eq_left eq],
    by rw [read,ite_eq_right (by intro h; cases h),ite_eq_left eq],
    by rw [read,ite_eq_right (by intro h; cases h),ite_eq_left eq]⟩

end JsProof.Test262.SmFieldBinding
