import FlowClassStringArguments
import FlowClassConfirm
import Test262StringSplitOrder

/-! A conversion method occupies a fresh function identity. Store
    that identity on the object before installing the next method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitOrder.OrderFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate)
open PrimitiveHome (key)
open Values (Text Datum)

def fieldsPlan (i : ObjectId) (ms : Methods) : Entries → Code Methods
  | [] => .done ms
  | (k,b) :: rest => .read fun h => fetch (h.node i) fun o =>
    if o.own k = none then (allocate {}).bind fun id => .read fun t =>
      .write (t.setNode i (o.put k (.fresh (.object id)))) (fieldsPlan i ((id,b) :: ms) rest)
    else .blocked "duplicate conversion method"

theorem fields_effect (i ms xs h) :
    effect (fieldsPlan i ms xs) h = (fields i h ms xs).map Prod.swap := by
  induction xs generalizing h ms with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,b⟩ := x
    rw [fieldsPlan,effect,fields]
    cases h.node i with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      by_cases absent : o.own k = none
      · rw [ite_eq_left absent,ite_eq_left absent]
        exact ih _ _
      rw [ite_eq_right absent,ite_eq_right absent]
      rfl

theorem constructed {i h ms xs t next} :
    fields i h ms xs = some (t,next) ↔ Built i h ms xs t next := by
  refine ⟨built,?_⟩
  intro yes
  induction yes with
  | done => rfl
  | add hit absent allocation _ ih =>
    rw [fields,hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left absent,allocation]
    exact ih

theorem fields_iff {i ms xs h t more} :
    Runs machine (fieldsPlan i ms xs) h more t ↔ Built i h ms xs t more := by
  rw [Flow.Linear.runs_iff,fields_effect,← constructed]
  cases fields i h ms xs with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some pair =>
    cases pair
    constructor <;> intro eq <;> cases eq <;> rfl

def literal (ms : Methods) (fields : Entries) (base : Object) : Code (V × Methods) :=
  (allocate base).bind fun i =>
    (fieldsPlan i ms fields).bind fun next => .done (.object i,next)

theorem literal_iff {ms xs o h v next t} :
    Runs machine (literal ms xs o) h (v,next) t ↔
      ∃ i s, h.allocate o = (i,s) ∧ v = .object i ∧ Built i s ms xs t next := by
  rw [literal,Flow.Linear.joined]
  constructor
  · rintro ⟨i,s,alloc,rest⟩
    obtain ⟨_,_,hit,last⟩ := Runs.bind_iff.mp rest
    cases last
    exact ⟨i,s,Option.some.inj alloc,rfl,fields_iff.mp hit⟩
  rintro ⟨i,s,alloc,rfl,ok⟩
  exact ⟨i,s,congrArg some alloc,.bind (fields_iff.mpr ok) .done⟩

end JsProof.Test262.StringSplitOrder.OrderFlow
