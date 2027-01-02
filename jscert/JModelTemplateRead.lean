import JModelTemplateRegistry
import Test262TemplateValuesTags

/-!
Run actual [[Get]] operations on the cooked array and its raw array.
The supported field reader has no result for an out-of-range spelling.
The result is independent of what a getter dispatcher would do.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateRead
open Test262 Test262.TemplateValues
open GeneratorMeta (Store V key)
open Objects (Calls ObjectId)
open Objects.Assign (indexKey)
open Flow.Linear (Code effect fetch)
open AsyncMachine (Ends)

def load (ops : Calls Unit) (i : ObjectId) (k : Objects.Key) : Code Store V :=
  (Flow.Plan.action (fun h => Objects.get ops h i k (.object i) 1) "missing get").bind fun
  | .normal value => .done value
  | _ => .blocked "abrupt template read"

def inspect (ops : Calls Unit) (i : ObjectId) (l : Literal V) : Field → Code Store V
  | .cooked j => fetch (Template.atIndex l.parts j) fun _ => load ops i (indexKey j)
  | .raw j => fetch (Template.atIndex l.parts j) fun _ =>
      (load ops i (key "raw")).bind fun
      | .object id => load ops id (indexKey j)
      | _ => .blocked "missing raw array"
  | .argument => fetch l.arguments.head? Flow.Plan.done

variable {ops : Calls Unit} {h t : Store} {i : ObjectId} {l : Literal V}

theorem load_eq {k : Objects.Key} {v : V}
    (read : Objects.Get ops h i k (.object i) 1 (.normal v,t)) :
    effect (load ops i k) h = some (v,t) := by
  rw [load,Flow.Linear.sequence,Flow.Linear.action,Objects.get_iff.mp read]
  rfl

theorem effect_eq (live : Template.Live h Template.base i l.parts)
    (bound : l.parts.length ≤ Objects.Arrays.maxLength) (ops : Calls Unit) (field : Field) :
    effect (inspect ops i l field) h = (field.eval l).map (fun v => (v,h)) := by
  cases field with
  | cooked j =>
    rw [inspect,Flow.Linear.lookup,Field.eval]
    cases found : Template.atIndex l.parts j with
    | none => rfl
    | some s => exact load_eq (live.get bound found ops).1
  | raw j =>
    rw [inspect,Flow.Linear.lookup,Field.eval]
    cases found : Template.atIndex l.parts j with
    | none => rfl
    | some s =>
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,load_eq (live.get bound found ops).2.1]
      exact load_eq (live.get bound found ops).2.2
  | argument =>
    rw [inspect,Flow.Linear.lookup,Field.eval]
    cases l.arguments.head? <;> rfl

theorem reads (live : Template.Live h Template.base i l.parts)
    (bound : l.parts.length ≤ Objects.Arrays.maxLength) (ops : Calls Unit) (field : Field) (v : V) :
    Ends (inspect ops i l field) h v h ↔ Access h i l field v := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq live bound,← access_iff live bound]
  cases field.eval l with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad⟩
  | some a =>
    rw [Option.map_some,Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    exact ⟨And.left,fun x => ⟨x,rfl⟩⟩

end JsProof.JSCert.Registered.TemplateRead
