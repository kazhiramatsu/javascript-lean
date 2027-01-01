import FlowClassConcatAllocate

/-! Allocate method tables and record fields in source order. Each getter
    has its own identity in the resulting realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ConcatScripts.ConcatFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect load load_effect)
open SearchEffects (bindName matchesError project)

def initHooks (o : Object) : Hooks → Code V
  | [] => (emit fun h => h.allocate o).bind fun i => .done (.object i)
  | (kind,none) :: rest => initHooks (o.put kind.key (.fresh (.primitive .null))) rest
  | (kind,some body) :: rest =>
    (emit fun h => SearchEffects.register h (.simple body)).bind fun i =>
      initHooks (o.put kind.key (.fresh (.object i))) rest

theorem hooks_effect (entries o h) :
    effect (initHooks o entries) h = some (hooks h o entries) := by
  induction entries generalizing o h with
  | nil => rfl
  | cons first rest ih =>
    rcases first with ⟨kind,_|body⟩
    · exact ih _ _
    rw [initHooks,sequence,Flow.Linear.emit_effect,hooks]
    exact ih _ _

def member : Item → Code Descriptor
  | .term t => (term t).bind fun v => .done (.fresh v)
  | .object methods => (initHooks SearchScripts.plain methods).bind fun v => .done (.fresh v)
  | .getter body => (emit fun h => SearchEffects.register h (.simple body)).bind fun i =>
      .done (.accessor (some i) none true true)

theorem member_effect (item h) : effect (member item) h = item.eval h := by
  cases item with
  | term x =>
    rw [member,sequence,term_effect,Item.eval]
    cases SearchEffects.evalTerm h x with
    | some pair => cases pair; rfl
    | none => rfl
  | object ms =>
    rw [member,sequence,hooks_effect,Item.eval]
    rfl
  | getter => rfl

def record (o : Object) : List (Key × Item) → Code V
  | [] => initHooks o []
  | (k,item) :: rest => (member item).bind fun d => record (o.put k d) rest

theorem record_effect (xs o h) : effect (record o xs) h = fields h o xs := by
  induction xs generalizing o h with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨k,item⟩
    rw [record,fields]
    apply receiving (member_effect item h)
    exact fun _ _ => ih _ _

def throwing (e : Fault) : Code V :=
  (emit fun h => SearchEffects.register h (.simple ⟨[],.fail e⟩)).bind fun i =>
  (emit fun t => t.allocate (SearchScripts.plain.put ctorKey
    (.data (.object i) true false true))).bind fun p =>
  .read fun u => .write (u.setNode i (SearchEffects.routine.put prototypeKey
    (.data (.object p) true false false))) (.done (.object i))

def input : Input → Code V
  | .shared a => RangeScripts.RangeFlow.input a
  | .throwing fault => throwing fault
  | .methods entries => initHooks SearchScripts.plain entries
  | .record attrs => record SearchScripts.plain attrs

theorem input_effect (arg h) : effect (input arg) h = evalInput h arg := by
  cases arg with
  | shared a => exact RangeScripts.RangeFlow.input_effect a h
  | throwing => rfl
  | methods entries => exact hooks_effect entries _ _
  | record attrs => exact record_effect attrs _ _

end JsProof.Test262.ConcatScripts.ConcatFlow
