import FlowClassProbeRead

/-! Resolve each receiver in the current store. Reading a constructor
    may fail before reading its prototype. Nested arguments shadowing is
    confined to non-strict calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentProbes.ProbeFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements isolate)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Code)

open ArgumentScripts.MapFlow (params params_effect collect collect_effect literal literal_effect)

def nested (names : List String) : Code Reply :=
  .read fun h => .write (bindName h "arguments" .undef) <|
  .read fun u => .write (bindName u "arguments" (.object arg)) <|
  (params names []).bind fun _ =>
    .read fun t => fetch (DescriptorScripts.lookup t "arguments") fun inner =>
    fetch (receiver t inner) fun i => get i Assign.lengthKey

def operation (strict : Bool) : Operation → Code Reply
  | .escape => .done (.normal (.object arg))
  | .read slot => get arg slot.key
  | .own slot => .read fun h => fetch (h.node arg) fun o =>
      .done (.normal (boolean (o.own slot.key).isSome))
  | .hidden slot => .read fun h =>
    (collect arg [] h.nodes.length).bind fun names =>
    .done (.normal (boolean (!names.contains slot.key)))
  | .erase slot => erase strict slot
  | .replace slot v => (literal v).bind fun rhs =>
    (set strict arg slot rhs).bind fun out => .done (out.map fun _ => .object arg)
  | .nested names => insist (!strict) (nested names)
  | .constructorPrototype =>
    (get arg constructorKey).bind fun
    | .normal v => .read fun t => fetch (receiver t v) fun i => get i prototypeKey
    | .typeError => .done .typeError
    | .throwValue v => .done (.throwValue v)

theorem nested_effect (names h) :
    effect (nested names) h = run false h (.nested names) := by
  rw [nested,effect,effect,effect,effect,sequence,params_effect]
  let t := nestedScope h names
  change effect (.read (fun u : Store => fetch (DescriptorScripts.lookup u "arguments") fun inner =>
      fetch (receiver u inner) fun i => get i Assign.lengthKey)) t =
    (do
      let inner ← DescriptorScripts.lookup t "arguments"
      read t (← receiver t inner) Assign.lengthKey)
  rw [effect]
  apply Reads.visit
  intro inner
  apply Reads.visit
  intro i
  exact get_effect ..

theorem operation_effect (strict op h) : effect (operation strict op) h = run strict h op := by
  cases op with
  | escape => rfl
  | read => exact get_effect ..
  | own slot =>
    rw [operation,effect,run]
    cases h.node arg <;> rfl
  | hidden slot =>
    rw [operation,effect,run]
    exact (collect_effect ..).then_do (fun _ => rfl)
  | erase => exact erase_effect ..
  | replace slot v =>
    rw [operation,run]
    apply (literal_effect h v).then_do
    intro rhs
    rw [sequence,set_effect]
    cases put strict h arg slot rhs with
    | none => rfl
    | some pair => cases pair; rfl
  | nested names =>
    cases strict with
    | false => exact nested_effect ..
    | true => rfl
  | constructorPrototype =>
    rw [operation,run,sequence,get_effect]
    cases read h arg constructorKey with
    | none => rfl
    | some pair =>
      rcases pair with ⟨out,t⟩
      cases out with
      | normal v =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [effect]
        change _ = (do read t (← receiver t v) prototypeKey)
        cases receiver t v with
        | none => rfl
        | some i => exact get_effect ..
      | _ => rfl

end JsProof.Test262.ArgumentProbes.ProbeFlow
