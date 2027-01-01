import FlowConstructorCheckArguments
import FlowConstructorCheckProbe
import Test262TypedArrayConstructor

/-! Extend the ordinary argument compiler with the singleton literal
array. Its fresh identity advances the same cursor as every other
argument, even when the subsequent construct check rejects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConstructorComposition
open TypedArrayConstructors
open TypedArrayBrands (Entry Store)
open ConstructorCheck (Code system Trace trace_iff expect expect_iff)
open Flow (Runs)
variable {p : TypedArrayConstructors.Program} {e : Entry} {n m : Nat}
  {member : TypedArrayConstructors.Member} {seed : Option Seed}
variable {arg : TypedArrayConstructors.Argument} {v : Actual}
  {xs ys : List TypedArrayConstructors.Argument} {vs : List Actual}

def argument : TypedArrayConstructors.Argument → Code Actual
  | .actual common => ConstructorCheck.argument common
  | .single x => ConstructorCheck.one fun i => .array i [x.value]

theorem argument_iff :
    Runs system (argument arg) n v m ↔ Prepared n arg v m := by
  constructor
  · intro ran
    cases arg with
    | actual => exact .common (ConstructorCheck.argument_iff.mp ran)
    | single x =>
      have one : Runs system (argument (.single x)) n (.array n [x.value]) (n+1) :=
        .read (.write .done)
      obtain ⟨rfl,rfl⟩ := ConstructorCheck.deterministic one ran
      exact .single
  · intro done
    cases done with
    | common step => exact ConstructorCheck.argument_iff.mpr step
    | single => exact .read (.write .done)

def arguments : List TypedArrayConstructors.Argument → Code (List Actual)
  | [] => .done []
  | x::rest => (argument x).bind fun y => (arguments rest).bind fun ys => .done (y::ys)

theorem arguments_iff : Runs system (arguments xs) n vs m ↔ Evaluated n xs vs m := by
  induction xs generalizing n vs with
  | nil => exact ⟨fun ran => by cases ran; exact .nil,fun ok => by cases ok; exact .done⟩
  | cons x xs ih =>
    rw [arguments,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,head,tail⟩
      obtain ⟨_,_,more,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .cons (argument_iff.mp head) (ih.mp more)
    · intro ok
      cases ok with
      | cons head tail =>
        exact ⟨_,_,argument_iff.mpr head,Runs.bind (ih.mpr tail) .done⟩

theorem arguments_trace : Trace (arguments xs) n vs m ↔ Evaluated n xs vs m :=
  trace_iff.trans arguments_iff

theorem arguments_append : Trace (arguments (xs ++ ys)) n vs m ↔
    ∃ mid front tail, Trace (arguments xs) n front mid ∧
      Trace (arguments ys) mid tail m ∧ vs = front ++ tail := by
  rw [arguments_trace]
  induction xs generalizing n vs with
  | nil =>
    constructor
    · intro done; exact ⟨n,[],_,arguments_trace.mpr .nil,arguments_trace.mpr done,rfl⟩
    · rintro ⟨_,_,_,head,tail,rfl⟩
      cases arguments_trace.mp head
      exact arguments_trace.mp tail
  | cons x xs ih =>
    rw [List.cons_append]
    constructor
    · intro done
      cases done with
      | cons first rest =>
        obtain ⟨_,_,_,head,tail,rfl⟩ := ih.mp rest
        exact ⟨_,_,_,arguments_trace.mpr (.cons first (arguments_trace.mp head)),tail,rfl⟩
    · rintro ⟨_,_,_,head,tail,rfl⟩
      cases arguments_trace.mp head with
      | cons first rest =>
        exact .cons first (ih.mpr ⟨_,_,_,arguments_trace.mpr rest,tail,rfl⟩)

end JsProof.Test262.TypedArrayConstructorComposition
