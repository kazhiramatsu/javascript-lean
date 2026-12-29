import Test262GeneratorArityFormals

/-!
Source locations are evaluated, including object and class member
installation. Declaration bindings and later metadata reads share the
same heap. Length requires both the static count and an actual own
data property read. Name descriptors use the destructive property
helper semantics, including its write and delete checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorArity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open FunctionMetadata (FunctionValue State Request Path Member Label Command Transition ascii number)
open Defaults (Formal)

inductive Site where
  | expression
  | objectMethod
  | classConstructor
  | classMethod (staticSide : Bool)
  | reference (name : String)
  deriving Repr, Lean.ToExpr

structure Subject where
  site : Site
  sig : Signature
  deriving Repr, Lean.ToExpr

def methodKey := Label.text (ascii "m")

def method (sig : Signature) (side : Bool) : Member :=
  ⟨side,.data,methodKey,sig.project⟩

def Subject.path (q : Subject) : Path :=
  match q.site with
  | .expression => ⟨.fresh (.function q.sig.project),[]⟩
  | .objectMethod => ⟨.fresh (.object [method q.sig false]),[methodKey]⟩
  | .classConstructor => ⟨.fresh (.classObject none q.sig.project.parameters []),[]⟩
  | .classMethod side =>
    let suffix := if side then [methodKey] else [.text (ascii "prototype"),methodKey]
    ⟨.fresh (.classObject none [] [method q.sig side]),suffix⟩
  | .reference name => ⟨.reference name,[]⟩

structure Binding where
  name : String
  sig : Signature
  deriving Repr, Lean.ToExpr

def Binding.command (b : Binding) : Command :=
  .declare .declaration b.name (some (.path (Subject.path ⟨.expression,b.sig⟩)))

def verifyName (sig : Signature) (req : Request) : Command :=
  .verify (.path (Subject.path ⟨.expression,sig⟩)) req

inductive Observation where
  | length (subject : Subject) (count : Nat)
  | name (sig : Signature) (req : Request)
  deriving Repr, Lean.ToExpr

def Observation.helper : Observation → Bool
  | .length .. => false
  | .name .. => true

def observe (s : State) : Observation → Option State
  | .name sig req => FunctionMetadata.execute s (verifyName sig req)
  | .length q n => do
    guard (decide (Defaults.arity q.sig.formals.ordinary = n))
    let (.object i,t) ← q.path.eval s [] | none
    let count ← FunctionMetadata.ownValue t i (key "length")
    guard (decide (count = num n))
    return t

inductive Saw (s : State) : Observation → State → Prop where
  | length {q : Subject} :
    Expected q.sig.formals n → q.path.eval s [] = some (.object i,t) →
    (∀ call, Get call t.h i (key "length") (.object i) 1 (.normal (num n),t.h)) →
    Saw s (.length q n) t
  | name : Transition s (verifyName sig req) t → Saw s (.name sig req) t

theorem seen {s c t} (ok : observe s c = some t) : Saw s c t := by
  cases c with
  | name => exact .name (FunctionMetadata.transition ok)
  | length q n =>
    rw [observe] at ok
    obtain ⟨_,matchCount,ok⟩ := unpack ok
    obtain ⟨⟨v,u⟩,site,ok⟩ := unpack ok
    cases v with
    | object id =>
      obtain ⟨actual,read,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      have eq : actual = num n := of_decide_eq_true (guarded same)
      subst actual
      exact .length (count_iff.mpr (of_decide_eq_true (guarded matchCount))) site
        (FunctionMetadata.own_read read)
    | _ => cases ok

def run (s : State) : List Observation → Option State
  | [] => some s
  | x::xs => do run (← observe s x) xs

inductive Run : State → List Observation → State → Prop where
  | done : Run s [] s
  | next : Saw s a t → Run t as' u → Run s (a::as') u

theorem ran {s rows u} (ok : run s rows = some u) : Run s rows u := by
  induction rows generalizing s with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    rw [run] at ok
    obtain ⟨_,first,tail⟩ := unpack ok
    exact .next (seen first) (ih tail)

structure Program where
  definitions : List Binding
  checks : List Observation
  deriving Repr, Lean.ToExpr

def Program.execute (p : Program) : Option State := do
  let s ← FunctionMetadata.series {} (p.definitions.map Binding.command)
  run s p.checks

def Program.matches (helper : Bool) (p : Program) :=
  !p.checks.isEmpty && p.checks.all fun x => decide (x.helper = helper)

def verify (helper : Bool) (p : Program) := p.matches helper && p.execute.isSome

def Passed (helper : Bool) (p : Program) :=
  p.matches helper = true ∧ ∃ s t,
    FunctionMetadata.Runs {} (p.definitions.map Binding.command) s ∧ Run s p.checks t

theorem verified {helper p} (ok : verify helper p = true) : Passed helper p := by
  obtain ⟨right,ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨right,?_⟩
  cases evaluated : p.execute with
  | none => rw [evaluated] at ok;cases ok
  | some t =>
    obtain ⟨s,bound,ok⟩ := unpack evaluated
    exact ⟨s,t,FunctionMetadata.runs bound,ran ok⟩
end JsProof.Test262.GeneratorArity
