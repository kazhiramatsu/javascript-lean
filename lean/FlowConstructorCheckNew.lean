import FlowConstructorCheckArguments
import FlowConstructorCheckProbe

/-!
new evaluates its target before its arguments and tests IsConstructor
after them. A successful VM step can deliver the expected TypeError only
at that last gate. Catching it retains every allocated argument identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ConstructorCheck
open Constructors
open Properties (Table Method)
open Values (Text Number)
open Flow (Runs)

variable {A B : Type} {sys : Flow.System Nat Empty Unit}
  {n m k : Nat} {now : Number} {p : Path} {a : Attempt} {form : Probe}
  {table : Table} {entry : Method} {names : List String}

abbrev Result := Objects.Completion Unit

def gate (callee : Callable) (_ : List Actual) : Code Result :=
  if isConstructor callee then .blocked "a constructible target needs a constructor body"
  else .done .typeError

theorem gate_iff {callee : Callable} {args : List Actual} {out : Result} :
    Runs sys (gate callee args) n out m ↔
      ¬ Constructible callee ∧ out = .typeError ∧ n = m := by
  cases callee with
  | ordinary => exact ⟨(fun bad => by cases bad),fun bad => False.elim (bad.1 .ordinary)⟩
  | method fn =>
    constructor
    · intro ran; cases ran; exact ⟨method_not_constructor fn,rfl,rfl⟩
    · rintro ⟨_,rfl,rfl⟩; exact .done

def construct (table : Table) (now : Number) (a : Attempt) : Code Result :=
  (target table now a).bind fun fn =>
    (arguments a.arguments).bind (gate (.method fn))

variable {out : Result}

theorem construct_iff : Runs sys (construct table now a) n out m ↔
    EvaluateNew table now a n out m := by
  rw [construct,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,selected,tail⟩
    obtain ⟨⟨_,path,bound⟩,rfl⟩ := target_iff.mp selected
    obtain ⟨_,_,args,dispatch⟩ := Runs.bind_iff.mp tail
    obtain ⟨bad,rfl,rfl⟩ := gate_iff.mp dispatch
    exact .rejects path bound (arguments_iff.mp args) bad
  · intro ok
    cases ok with
    | rejects path bound args bad =>
      exact ⟨_,_,target_iff.mpr ⟨⟨_,path,bound⟩,rfl⟩,
        Runs.bind (arguments_iff.mpr args) (gate_iff.mpr ⟨bad,rfl,rfl⟩)⟩

theorem construct_trace : Trace (construct table now a) n out m ↔
    EvaluateNew table now a n out m := trace_iff.trans construct_iff

theorem split_new (run : Trace (construct table now a) n out m) :
    ∃ fn actual,
      Trace (target table now a) n fn n ∧
      Trace (arguments a.arguments) n actual m ∧
      Trace (gate (.method fn) actual) m out m ∧
      ¬ Constructible (.method fn) ∧
      out = .typeError ∧ actual.length = a.arguments.length ∧
      m = n + allocationCount a.arguments := by
  cases construct_trace.mp run with
  | rejects path bound args bad =>
    exact ⟨_,_,trace_iff.mpr (target_iff.mpr ⟨⟨_,path,bound⟩,rfl⟩),
      arguments_trace.mpr args,trace_iff.mpr (gate_iff.mpr ⟨bad,rfl,rfl⟩),bad,rfl,
      args.arity,allocations args⟩

def catchError : Result → Code Unit
  | .typeError => .done ()
  | _ => .blocked "expected a TypeError from new"

theorem catch_iff :
    Runs sys (catchError out) n () m ↔ out = .typeError ∧ n = m := by
  cases out with
  | typeError =>
    exact ⟨fun ok => by cases ok; exact ⟨rfl,rfl⟩,fun ⟨_,eq⟩ => by cases eq; exact .done⟩
  | _ => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩

def attempt (table : Table) (now : Number) (a : Attempt) : Code Unit :=
  (construct table now a).bind catchError

theorem attempt_iff : Runs sys (attempt table now a) n () m ↔
    EvaluateNew table now a n .typeError m := by
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,invoked,handler⟩
    obtain ⟨rfl,rfl⟩ := catch_iff.mp handler
    exact construct_iff.mp invoked
  · intro ok
    exact ⟨_,_,construct_iff.mpr ok,catch_iff.mpr ⟨rfl,rfl⟩⟩

theorem attempt_trace :
    Trace (attempt table now a) n () m ↔ EvaluateNew table now a n .typeError m :=
  trace_iff.trans attempt_iff

theorem unresolved {setup : Option Binding} {path : Path}
    (bad : resolve setup path = none) (init : a.setup = setup) (callee : a.target = path) :
    ¬ Trace (construct table now a) n out m := by
  intro ok
  cases construct_trace.mp ok with
  | rejects got _ _ _ =>
    rw [init,callee] at got
    have yes := (resolve_iff now).mpr got
    rw [bad] at yes
    cases yes

theorem unbound (bad : ∀ names, Resolves now a.setup a.target names →
    Constructors.lookup table names = none) : ¬ Trace (construct table now a) n out m := by
  intro ok
  cases construct_trace.mp ok with
  | rejects path hit _ _ =>
    have yes := lookup_iff.mpr hit
    rw [bad _ path] at yes
    cases yes

end JsProof.Test262.ConstructorCheck
