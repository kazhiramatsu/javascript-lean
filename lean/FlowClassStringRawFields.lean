import FlowClassStringCodesShared
import FlowClassStringRawScan
import Test262StringRaw

/-! Build template objects in evaluation order. Each field is installed on the current node after its input has finished. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRaw.RawFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V fire fires allocate)
open StringCalls.ArgumentFlow (input input_effect args_effect)
open StringCodes.CodesFlow (inputs_iff reference reference_iff inspect inspect_iff)
open PrimitiveHome (key)
open Values (Text)

def put (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  .read fun h => fetch (h.node i) fun o =>
  insist (decide (o.own k = none)) (.write (h.setNode i (o.put k (.fresh v))) (.done ()))

theorem put_iff {i k v h t} :
    Runs machine (put i k v) h () t ↔
      ∃ o, h.node i = some o ∧ o.own k = none ∧ t = h.setNode i (o.put k (.fresh v)) := by
  rw [put,Flow.Linear.runs_iff,effect,Flow.Linear.lookup,Option.bind_eq_bind,Assign.bind_some_iff]
  constructor
  · rintro ⟨o,found,hit⟩
    by_cases fresh : o.own k = none
    · rw [insist,decide_eq_true fresh,ite_eq_left rfl] at hit
      cases hit
      exact ⟨o,found,fresh,rfl⟩
    rw [insist,decide_eq_false fresh,ite_eq_right (by decide)] at hit
    cases hit
  rintro ⟨o,found,fresh,rfl⟩
  exact ⟨o,found,by rw [insist,decide_eq_true fresh];rfl⟩

def field (i : ObjectId) (entry : Key × StringCalls.Input) : Code Unit :=
  (input entry.2).bind (put i entry.1)

theorem fields_iff {i h xs t} :
    Runs machine (Flow.Series.compile (field i) xs) h () t ↔ Built i h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,one,rest⟩
      obtain ⟨v,s,read,write⟩ := Flow.Linear.joined.mp one
      rw [input_effect] at read
      obtain ⟨_,found,fresh,rfl⟩ := put_iff.mp write
      exact .add read found fresh (ih.mp rest)
    intro all
    cases all with
    | add read found fresh later =>
      refine ⟨_,Flow.Linear.joined.mpr ⟨_,_,?_,put_iff.mpr ⟨_,found,fresh,rfl⟩⟩,ih.mpr later⟩
      rw [input_effect]
      exact read

end JsProof.Test262.StringRaw.RawFlow
