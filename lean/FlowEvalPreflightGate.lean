import FlowEvalObject
import Test262EvalPreflightState

/-!
EvalDeclarationInstantiation in ECMA-262 edition 16 §19.2.1.3.
A lexical collision wins before any descriptor check. The ordinary
global property queries are pure, including when names repeat. ES5
JsInterpreter.v binding_inst_function_decls installs each function
while walking the list. Here the entire check precedes installation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalPreflightComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open EvalPreflight (Scope Body Shell Destination Verdict ErrorKind Scenario State)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store declare declare_eq)
variable {s t u : State} {g h : Object} {caller direct strict : Bool} {sc : Scope} {p : Scenario}
  {d : Destination} {error : ErrorKind} {b : Body} {c : EvalResult.Completion} {v : V}


variable {A : Type} {test : State → A → Bool} {xs ys : List A} {ok : Bool}

def every (test : State → A → Bool) : List A → Code State Bool
  | [] => .done true
  | x::xs => .read fun s => if test s x then every test xs else .done false

theorem every_eq (test : State → A → Bool) (xs : List A) (s : State) :
    effect (every test xs) s = some (xs.all (test s),s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [every,effect,List.all_cons]
    cases test s x with
    | true => exact ih
    | false => rfl

theorem append :
    Trace (every test (xs ++ ys)) s ok t ↔
      Trace ((every test xs).bind fun passed =>
        if passed then every test ys else .done false) s ok t := by
  rw [Trace,Trace,trace_iff,trace_iff,every_eq,sequence,every_eq,List.all_append]
  cases xs.all (test s) with
  | false => rfl
  | true =>
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_left rfl,every_eq]
    exact Iff.rfl

def clear (sc : Scope) (direct strict : Bool) (b : Body) : Code State Bool :=
  every (fun _ n => !ScopeEval.clashes n.id (sc.interval direct strict)) b.declarations

def descriptors (b : Body) : Code State Bool :=
  every (fun s n => EvalPreflight.allowed s.globalObj n) b.declarations

theorem descriptors_iff :
    Trace (descriptors b) s true t ↔ EvalPreflight.Definable s.globalObj b.declarations ∧ s = t := by
  rw [Trace,trace_iff,descriptors,every_eq,Option.some.injEq,Prod.mk.injEq,
    ← EvalPreflight.definable_iff]

def gate (sc : Scope) (direct strict : Bool) (b : Body) : Code State Verdict :=
  (clear sc direct strict b).bind fun free =>
    if free then
      let dest := sc.destination direct strict
      if dest = .global then (descriptors b).bind fun allowed =>
        .done (if allowed then .ready .global else .typeError)
      else .done (.ready dest)
    else .done .syntaxError

theorem gate_eq (sc : Scope) (direct strict : Bool) (b : Body) (s : State) :
    effect (gate sc direct strict b) s = some (EvalPreflight.code direct strict sc b s,s) := by
  rw [gate,clear,sequence,every_eq,EvalPreflight.code,EvalPreflight.preflight,EvalPreflight.noClash]
  dsimp only [Option.bind,Bind.bind]
  split
  · split
    · rw [sequence,descriptors,every_eq];rfl
    · rfl
  · rfl

theorem gate_iff {out} : Trace (gate sc direct strict b) s out t ↔
    EvalPreflight.code direct strict sc b s = out ∧ s = t := by
  rw [Trace,trace_iff,gate_eq,Option.some.injEq,Prod.mk.injEq]

theorem ready : Trace (gate sc direct strict b) s (.ready d) t ↔
    (EvalPreflight.noClash sc direct strict b.declarations = true ∧
      sc.destination direct strict = d ∧ (d = .global → EvalPreflight.Definable s.globalObj b.declarations))
    ∧ s = t := gate_iff.trans (and_congr EvalPreflight.ready_iff Iff.rfl)

theorem syntax_error : Trace (gate sc direct strict b) s .syntaxError t ↔
    (¬ ∀ n ∈ b.declarations, ¬ ScopeEval.Clash n.id (sc.interval direct strict)) ∧ s = t :=
  gate_iff.trans (and_congr EvalPreflight.syntax_iff Iff.rfl)

theorem type_error : Trace (gate sc direct strict b) s .typeError t ↔
    (EvalPreflight.noClash sc direct strict b.declarations = true ∧
      sc.destination direct strict = .global ∧ ¬ EvalPreflight.Definable s.globalObj b.declarations)
    ∧ s = t :=
  gate_iff.trans (and_congr EvalPreflight.type_iff Iff.rfl)

end JsProof.Test262.EvalPreflightComposition
