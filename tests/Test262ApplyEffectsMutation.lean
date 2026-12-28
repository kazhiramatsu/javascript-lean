import Test262ApplyEffects
import Test262Reflexivity

/-!
Synthetic control for the state passed between argument reads. The
prototype owns index 1. Its getter checks the mark set by index 0
on the original receiver, then overwrites index 2 on that receiver.
The throwing variant must stop before the getter at index 2.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ApplyEffects.Mutation
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)

private abbrev parentId := 10
private abbrev listId := 11
private abbrev byLength := 12
private abbrev byZero := 13
private abbrev byOne := 14
private abbrev byTwo := 15

private def str (v : String) : V := .primitive (.text (units v))
private def accessor (i : ObjectId) : Descriptor := .accessor (some i) none true true

private def input (stop : Bool) : Store :=
  let parent := (plain objectProto).put (indexKey 1) (accessor byOne)
  let owner := (plain parentId).put (own "mark") (.fresh (str "r"))
  let owner := owner.put (indexKey 2) (if stop then accessor byTwo else .fresh (str "old"))
  let owner := (owner.put lengthKey (accessor byLength)).put (indexKey 0) (accessor byZero)
  {initial with nodes := initial.nodes ++ [parent,owner] ++ List.replicate 4 (plain functionProto)}

private def record (g : ObjectId) (self : V) (h : Store) : Store :=
  {h with extra := {h.extra with getters := h.extra.getters ++ [(g,self)]}}

private def callbacks (stop : Bool) : Calls State := fun g self args h =>
  let s := record g self h
  match self with
  | .object id =>
    if !args.isEmpty then (.typeError,s)
    else if g == byLength then
      let n := (NumericText.toNumber (units "3.9")).getD .posZero
      (.normal (.primitive (.number n)),s)
    else if g == byZero then
      match Objects.set getters s id (own "mark") (str "b") self s.nodes.length with
      | some (.normal true,t) => (.normal (num 2),t)
      | _ => (.typeError,s)
    else if g == byOne then
      match Objects.get getters s id (own "mark") self s.nodes.length with
      | some (.normal mark,t) =>
        if mark != str "b" then (.typeError,t)
        else if stop then (.throwValue (.object receiver),t)
        else match Objects.set getters t id (indexKey 2) (str "new") self t.nodes.length with
          | some (.normal true,u) => (.normal (num 4),u)
          | _ => (.typeError,t)
      | _ => (.typeError,s)
    else (.typeError,s)
  | _ => (.typeError,s)

private def run (stop : Bool) (method : Method) (budget : Nat) := do
  let (res,h) ← applyWith method active (ordinary (callbacks stop) conversion)
    budget (invoke true .bump) (input stop) (.object target) (.primitive .null) (.object listId)
  return (res,h.extra.getters,h.extra.calls)

private def order : List (ObjectId × V) :=
  [(byLength,.object listId),(byZero,.object listId),(byOne,.object listId)]

theorem inherited_mutation : run false .function 3 =
    some (.normal .undef,order,[⟨.primitive .null,[num 2,num 4,str "new"]⟩]) := by kernel_rfl

theorem inherited_throw : run true .reflect 2 =
    some (.throwValue (.object receiver),order,[]) := by kernel_rfl

theorem missing_last_argument : run false .reflect 2 = none := by kernel_rfl
theorem missing_throw : run true .function 1 = none := by kernel_rfl

end JsProof.Test262.ApplyEffects.Mutation

#print axioms JsProof.Test262.ApplyEffects.Mutation.inherited_mutation
#print axioms JsProof.Test262.ApplyEffects.Mutation.inherited_throw
#print axioms JsProof.Test262.ApplyEffects.Mutation.missing_last_argument
#print axioms JsProof.Test262.ApplyEffects.Mutation.missing_throw
