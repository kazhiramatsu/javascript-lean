import FlowConstructorCheckPlan

/-!
Evaluate arguments left-to-right. The raw-array record is allocated
before its inner array, and a shared buffer before its view. Both
intermediate identities are observable even on rejection by new.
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

def fresh : Code Nat := .read fun n => .write (n+1) (.done n)

def one (wrap : Nat → Actual) : Code Actual := fresh.bind fun i => .done (wrap i)

def two (wrap : Nat → Nat → Actual) : Code Actual :=
  fresh.bind fun i => fresh.bind fun j => .done (wrap i j)

def argument : Argument → Code Actual
  | .literal x => .done (.datum x.value)
  | .globalFunction => .done .globalFunction
  | .object => one .object
  | .array => one fun i => .array i []
  | .one => one fun i => .array i [.number (Number.ofNat 1)]
  | .rawArray => two fun obj raw => .rawArray raw obj
  | .arrow => one (.closure .arrow)
  | .function => one (.closure .function)
  | .freshSymbol => one .symbol
  | .sharedView => two .int32View

variable {arg : Argument} {v : Actual} {args rest : List Argument} {vs : List Actual}

theorem fresh_iff : Runs sys fresh n k m ↔ n = k ∧ n+1 = m :=
  Runs.read_iff.trans (Runs.write_iff.trans Runs.done_iff)

theorem argument_run (step : ArgumentStep n arg v m) :
    Runs sys (argument arg) n v m := by
  cases step with
  | literal | globalFunction => exact .done
  | object | array | one | arrow | function | symbol => exact .read (.write .done)
  | rawArray | sharedView => exact .read (.write (.read (.write .done)))

theorem argument_iff : Runs sys (argument arg) n v m ↔ ArgumentStep n arg v m := by
  refine ⟨?_,argument_run⟩
  intro ran
  have expected := arg.step n
  obtain ⟨rfl,rfl⟩ := deterministic (argument_run expected) ran
  exact expected

def arguments : List Argument → Code (List Actual)
  | [] => .done []
  | x::xs => (argument x).bind fun y => (arguments xs).bind fun ys => .done (y::ys)

theorem arguments_iff : Runs sys (arguments args) n vs m ↔ Arguments n args vs m := by
  induction args generalizing n vs with
  | nil => exact ⟨fun ran => by cases ran; exact .done,fun ok => by cases ok; exact .done⟩
  | cons x xs ih =>
    rw [arguments,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,tail⟩
      obtain ⟨_,_,many,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .more (argument_iff.mp first) (ih.mp many)
    · intro ok
      cases ok with
      | more first many => exact ⟨_,_,argument_run first,Runs.bind (ih.mpr many) .done⟩

theorem arguments_trace : Trace (arguments args) n vs m ↔ Arguments n args vs m :=
  trace_iff.trans arguments_iff

theorem arguments_append : Trace (arguments (args ++ rest)) n vs m ↔
    ∃ mid left right, Trace (arguments args) n left mid ∧
      Trace (arguments rest) mid right m ∧ vs = left ++ right := by
  rw [arguments_trace]
  induction args generalizing n vs with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro run; exact ⟨n,[],_,arguments_trace.mpr .done,arguments_trace.mpr run,rfl⟩
    · rintro ⟨_,_,_,start,tail,rfl⟩
      cases arguments_trace.mp start
      exact arguments_trace.mp tail
  | cons x xs ih =>
    rw [List.cons_append]
    constructor
    · intro run
      cases run with
      | more first many =>
        obtain ⟨_,_,_,left,right,rfl⟩ := ih.mp many
        exact ⟨_,_,_,arguments_trace.mpr (.more first (arguments_trace.mp left)),right,rfl⟩
    · rintro ⟨_,_,_,start,tail,rfl⟩
      cases arguments_trace.mp start with
      | more first many =>
        exact .more first (ih.mpr ⟨_,_,_,arguments_trace.mpr many,tail,rfl⟩)

def cost : Argument → Nat
  | .literal _ | .globalFunction => 0
  | .rawArray | .sharedView => 2
  | _ => 1

def allocationCount : List Argument → Nat
  | [] => 0
  | x::xs => cost x + allocationCount xs

theorem allocations (ok : Arguments n args vs m) : m = n + allocationCount args := by
  induction ok with
  | done => rfl
  | more step _ ih =>
    rw [allocationCount,← Nat.add_assoc]
    cases step <;> exact ih

end JsProof.Test262.ConstructorCheck
