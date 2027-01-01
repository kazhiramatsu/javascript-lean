import FlowClassStringSimple

/-! Evaluate fields and arguments from left to right. A method gets a
    fresh identity and an entry in the table before the next initializer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringScripts.StringFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open Flow.Linear.Gate (changed)
open Flow.Linear (effect_of_implements)

def member : Member → Code Descriptor
  | .datum d => .done (.fresh (.primitive d))
  | .method body => (allocate {}).bind fun i => .read fun t =>
      .write {t with extra.bodies := (i,body) :: t.extra.bodies} (.done (.fresh (.object i)))

theorem member_effect (x h) : effect (member x) h = field x h := by
  cases x <;> rfl

def entries (o : Object) : List (Key × Member) → Code Object
  | [] => .done o
  | (k,x) :: rest =>
    insist (decide (o.own k = none)) <|
      (member x).bind fun d => entries (o.put k d) rest

theorem entries_effect (xs o h) : effect (entries o xs) h = fields o xs h := by
  induction xs generalizing o h with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨k,x⟩
    dsimp only [entries,fields]
    by_cases fresh : o.own k = none
    · rw [decide_eq_true fresh,show (guard (o.own k = none) : Option Unit) = some () from
        by unfold guard; rw [ite_eq_left fresh]; rfl]
      dsimp only [insist,Option.bind_eq_bind,Option.bind_some,ite_true]
      apply receiving (member_effect x h)
      exact fun d t => ih (o.put k d) t
    · rw [decide_eq_false fresh,show (guard (o.own k = none) : Option Unit) = none from
        by unfold guard; rw [ite_eq_right fresh]; rfl]
      rfl

def operand : Argument → Code V
  | .simple x => basic x
  | .name id => .read fun h => fetch (h.extra.read id) .done
  | .object xs => (entries (proto 0) xs).bind object

theorem operand_effect (arg h) : effect (operand arg) h = evaluate arg h := by
  cases arg with
  | simple x => exact basic_effect x h
  | name id =>
    dsimp only [operand,effect,evaluate]
    apply Reads.visit
    intros
    rfl
  | object xs =>
    dsimp only [operand,evaluate]
    apply receiving (entries_effect xs (proto 0) h)
    intros
    rfl

theorem arguments_effect (xs h) :
    effect (Flow.Events.compile operand xs) h = arguments xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [Flow.Events.compile,arguments]
    apply receiving (operand_effect x h)
    intro _ t
    apply receiving (ih t)
    intros
    rfl

end JsProof.Test262.StringScripts.StringFlow
