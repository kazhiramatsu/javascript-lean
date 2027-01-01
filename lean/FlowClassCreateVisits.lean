import FlowClassCreateResult

/-! Check the prototype chain one parent at a time. This script fragment
    visits only the target's own enumerable strings, in its key order.
    The loop body changes only local bindings. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreate.CreateFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)

def quietParents : Nat → Option ObjectId → Code Bool
  | _,none => .done true
  | 0,some _ => .done false
  | n+1,some i =>
    .read fun h =>
    match h.node i with
    | none => .done false
    | some o =>
      if o.ownKeys.all (fun k => !Creation.visible o k) then quietParents n o.prototype
      else .done false

theorem quiet_effect (fuel i h) :
    effect (quietParents fuel i) h = some (quietChain h fuel i,h) := by
  induction fuel generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | none => rfl
    | some id =>
      rw [quietParents,effect,quietChain]
      cases h.node id with
      | none => rfl
      | some o =>
        dsimp only
        cases o.ownKeys.all (fun k => !Creation.visible o k) with
        | false => rfl
        | true => exact ih o.prototype

def visit (x dest : String) (k : Key) (o : Object) : List Key → Code Unit
  | [] => .done ()
  | .symbol _ :: rest => .read fun _ => visit x dest k o rest
  | .string label :: rest =>
    fetch (o.own (.string label)) fun d =>
    if !d.enumerable then visit x dest k o rest
    else (update x (.primitive (.text label))).bind fun _ =>
      (if k = .string label then update dest (flag true) else .done ()).bind fun _ =>
        visit x dest k o rest

theorem visit_effect (x dest k o keys h) :
    effect (visit x dest k o keys) h = (visits h x dest k o keys).map receipt := by
  induction keys generalizing h with
  | nil => rfl
  | cons name rest ih =>
    cases name with
    | symbol => exact ih h
    | string label =>
      rw [visit,visits]
      cases o.own (.string label) with
      | none => rfl
      | some d =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases !d.enumerable with
        | true => exact ih h
        | false =>
          rw [ite_eq_right (show ¬ false = true by decide),ite_eq_right (show ¬ false = true by decide)]
          refine Flow.Linear.Framed.then_heap (updated _ _ _) ?_
          intro t
          by_cases matchesKey : k = .string label
          · rw [ite_eq_left matchesKey,ite_eq_left matchesKey]
            exact Flow.Linear.Framed.then_heap (updated ..) ih
          · rw [ite_eq_right matchesKey,ite_eq_right matchesKey]
            exact ih t

def enumerate (x : String) (b : Base) (k : Key) (dest : String) : Code Unit :=
  (base b).bind fun id =>
  .read fun h =>
  insist (h.extra.created.contains id) <|
  fetch (h.node id) fun obj =>
  insist (decide (x ≠ dest)) <|
  (quietParents h.nodes.length obj.prototype).bind fun quiet =>
  insist quiet (visit x dest k obj obj.ownKeys)

theorem enumerate_effect (x b k dest h) :
    effect (enumerate x b k dest) h = (phase h (.enumerate x b k dest)).map receipt := by
  rw [enumerate,sequence,base_effect,phase]
  cases address h b with
  | none => rfl
  | some id =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [effect]
    cases h.extra.created.contains id with
    | false => rfl
    | true =>
      rw [show (guard true : Option Unit) = some () from rfl]
      dsimp only [Option.bind_some,insist]
      rw [ite_eq_left rfl]
      cases h.node id with
      | none => rfl
      | some obj =>
        dsimp only [fetch,Option.bind_some]
        cases decide (x ≠ dest) with
        | false => rfl
        | true =>
          rw [ite_eq_left rfl,sequence,quiet_effect]
          cases quietChain h h.nodes.length obj.prototype with
          | false => rfl
          | true => exact visit_effect x dest k obj obj.ownKeys h

end JsProof.Test262.ObjectCreate.CreateFlow
