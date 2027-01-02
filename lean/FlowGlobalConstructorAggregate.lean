import FlowGlobalConstructorProbe

/-!
The only admissible AggregateError input is a newly evaluated
empty array. Its projected iterator still takes one step, closes,
allocates a result object, then reads done without reading value.
The private iterator heap never consumes a public identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructorComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Number)
open Objects (Heap ObjectId)
open GeneratorMeta (V)
open Constructors (Actual Arguments)
open GlobalConstructor (Store Input Payload Created EvaluateNew)
variable {k : Builtin} {args : Input} {vs : List Actual} {n m : Nat}
  {p : GlobalConstructor.Program} {strings : Bool} {out : Objects.Completion ObjectId}

open Objects.Iteration Objects
open GlobalConstructor (arrayWorld iterate)

abbrev Cursor := Indexed.World Unit

def drain : Code Cursor (List V) :=
  .read fun w =>
    fetch (Indexed.next iterate w) fun (j,t) =>
      .write t <| .read fun final =>
        fetch (Indexed.read final.heap j IteratorResult.doneKey) fun
        | .primitive (.flag true) => .done []
        | _ => .blocked "expected exhausted array"

theorem drained {s t : Cursor} :
    Trace drain s [] t ↔ Indexed.Collected iterate s [] t := by
  rw [Trace,trace_iff,drain,effect,Flow.Linear.lookup]
  constructor
  · intro hit
    obtain ⟨⟨j,u⟩,step,hit⟩ := GeneratorMeta.unpack hit
    dsimp only at hit
    rw [effect,effect,Flow.Linear.lookup] at hit
    obtain ⟨v,read,hit⟩ := GeneratorMeta.unpack hit
    cases v with
    | primitive d =>
      cases d with
      | flag b =>
        cases b with
        | true =>
          change some (([] : List V),u) = some ([],t) at hit
          cases hit
          exact .stop (Indexed.step_iff.mp step) read
        | false => cases hit
      | _ => cases hit
    | _ => cases hit
  · intro done
    cases done with
    | stop step get =>
      rw [Indexed.step_iff.mpr step]
      dsimp only [Bind.bind,Option.bind]
      rw [effect,effect,Flow.Linear.lookup,get]
      rfl

def aggregate : Code Nat Payload :=
  (isolate arrayWorld drain).bind fun pair => .done (.aggregate pair.1)

theorem aggregated (n) : Trace aggregate n (.aggregate []) n := by
  obtain ⟨t,ran⟩ := GlobalConstructor.no_errors
  exact bind_iff.mpr ⟨([],t),n,isolate_trace.mpr ⟨drained.mpr ran,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem aggregate_iff {addr payload} :
    Trace aggregate n payload m ↔
      Created .aggregate [.array addr []] payload ∧ n = m := by
  constructor
  · intro trace
    obtain ⟨eq,rfl⟩ := AnnexEvalComposition.unique (aggregated n) trace
    subst payload
    obtain ⟨t,ran⟩ := GlobalConstructor.no_errors
    exact ⟨.aggregate ran,rfl⟩
  · rintro ⟨built,rfl⟩
    cases built;exact aggregated _

end JsProof.Test262.GlobalConstructorComposition
