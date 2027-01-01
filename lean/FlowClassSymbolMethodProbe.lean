import FlowClassSymbolMethodWrapper

/-! A wrapper fails String conversion for every slot, even for a symbolic
    input whose identity is absent from the journal. Only this branch may
    use a representative slot. Observable calls require the actual identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.SymbolMethod.MethodFlow
open SymbolPrototype
open SymbolRegistryScript (State V Output Fault)
open SymbolRegistryScript.RegistryFlow (Code expr expr_effect)
open Symbols (Pool Token)
open Flow.Linear (effect sequence fetch insist machine isolate effect_of_implements)
open Flow.Linear.Commands (receipt)

def execute (prior : Pool) (v : V) : Action → Code Reply
  | .explicit m => attempt prior false m v
  | .inherited m => insist (brand v).isSome (attempt prior true m v)
  | .stringify => match v with
    | .token _ => attempt prior false .toString v
    | .wrapped token => .read fun s =>
      let pool := Symbols.replay prior s.history
      stringifyWrapper pool ((token.resolve pool).getD 0)
    | _ => .blocked "expected a Symbol receiver"
  | .ownsDescription => insist (brand v).isSome
      (.done (.ok (.primitive (.flag (wrapper.own Member.description.key).isSome))))

theorem execute_effect (prior v a s) :
    effect (execute prior v a) s = perform s v a := by
  cases a with
  | explicit m => exact attempt_effect prior false m v s (fun e => nomatch e)
  | inherited m =>
    rw [execute,perform]
    cases hit : (brand v).isSome with
    | false => rfl
    | true => exact attempt_effect prior true m v s (fun _ => hit)
  | stringify =>
    cases v with
    | token t => exact attempt_effect prior false .toString (.token t) s (fun e => nomatch e)
    | wrapped t => exact stringify_effect ..
    | _ => rfl
  | ownsDescription =>
    rw [execute,perform]
    cases (brand v).isSome <;> rfl

def query (prior : Pool) : Probe → Code Reply
  | .value x => expr x
  | .operation a x => SymbolRegistryScript.RegistryFlow.next (expr x) fun v => execute prior v a

theorem query_effect (prior p s) : effect (query prior p) s = evaluate s p := by
  cases p with
  | value => exact expr_effect ..
  | operation a x =>
    rw [query,evaluate]
    apply SymbolRegistryScript.RegistryFlow.next_effect (expr_effect x s)
    intro t v
    exact execute_effect ..

end JsProof.Test262.SymbolMethod.MethodFlow
