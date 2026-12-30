import Test262RegExpDirectionalVarCall

/-! Hoist all var declarations once. Execute each initializer and each
assertion in order. The same state is threaded across the full list. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpDirectionalVar
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpIterator (globalId)
open StringBoundGlobal (place Placed placed)
open RegExpDirectional (Literal Frame Expected)
open PrimitiveHome (key)


inductive Step where
  | init (name : String) (rhs : Init)
  | test (name : String) (a : Action) (expected : Expected)
  deriving Lean.ToExpr

abbrev Program := List Step

def names : Program → List String
  | [] => []
  | .init name _::xs => name::names xs
  | .test ..::xs => names xs

def hasTest : Program → Bool
  | [] => false
  | .init ..::xs => hasTest xs
  | .test ..::_ => true

def run (e : Env) : Program → Option Env
  | [] => some e
  | .init name rhs::xs => do run (← install e name rhs) xs
  | .test name a g::xs => do run (← execute e name a g) xs

inductive Trace : Env → Program → Env → Prop where
  | done : Trace e [] e
  | init : Installed e name rhs u → Trace u xs t → Trace e (.init name rhs::xs) t
  | test : Executed e name a g u → Trace u xs t → Trace e (.test name a g::xs) t

theorem trace (ok : run e p = some t) : Trace e p t := by
  induction p generalizing e with
  | nil => cases ok; exact .done
  | cons step _ ih =>
    cases step with
    | init =>
      obtain ⟨_,write,rest⟩ := Assign.bind_some_iff.mp ok
      exact .init (installed write) (ih rest)
    | test =>
      obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
      exact .test (executed test) (ih rest)

def start (p : Program) : Option Env := do
  guard (hasTest p)
  let h ← StringBoundGlobal.declareAll StringPattern.initial (names p)
  run {heap := h} p

def check (p : Program) := (start p).isSome

def Verified (p : Program) :=
  hasTest p = true ∧ ∃ h t,
    (∀ strict, StringBoundGlobal.Declared strict StringPattern.initial (names p) h) ∧
    Trace {heap := h} p t

theorem verified (ok : check p = true) : Verified p := by
  cases hit : start p with
  | none => rw [check,hit] at ok;cases ok
  | some t =>
    obtain ⟨_,yes,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨h,decl,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨GeneratorMeta.guarded yes,h,t,fun strict => StringBoundGlobal.declared decl strict,
      trace last⟩

end JsProof.Test262.RegExpDirectionalVar
