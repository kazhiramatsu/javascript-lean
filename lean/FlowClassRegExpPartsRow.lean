import FlowClassRegExpPartsMethods
import FlowSeries
import Test262RegExpParts

/-! Resolve the method and receiver before evaluating either operand.
    Borrowed invocations share the same @@split schedule as literals. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpParts.PartsFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open RegExpItems.ItemFlow (existsAt exists_effect present goals goals_iff)
open RegExpProtocol (Slot Instance)
open StringCast (Frame Registry Fields)
open Values (Text)

open RegExpProtocol.ProtocolFlow (receiver receiver_iff operand operand_iff)

def row (slot : Slot) (ms : Registry) (p : Row) : Code Unit :=
  (receiver .split slot p.target.base).bind fun r =>
    (operand slot p.subject).bind fun arg =>
      (operand slot p.limit).bind fun lim =>
        applyPlan (table r.1 p.target.source ms) (ops r.1 p.target.source ms)
          r.2 arg lim p.expected

theorem row_iff {slot ms p h t} :
    Runs machine (row slot ms p) h () t ↔ Step slot ms h p t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨⟨src,v⟩,u,ready,rest⟩
    obtain ⟨arg,y,first,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨lim,z,second,invoke⟩ := Runs.bind_iff.mp rest
    obtain ⟨a,eq⟩ := operand_iff.mp first
    subst y
    obtain ⟨b,eq⟩ := operand_iff.mp second
    subst z
    obtain ⟨out,ran,seen⟩ := (apply_iff (table_iff ..) rfl).mp invoke
    exact ⟨src,v,u,arg,lim,out,receiver_iff.mp ready,a,b,ran,seen⟩
  rintro ⟨src,v,u,arg,lim,out,ready,a,b,ran,seen⟩
  exact ⟨(src,v),u,receiver_iff.mpr ready,.bind (operand_iff.mpr ⟨a,rfl⟩)
    (.bind (operand_iff.mpr ⟨b,rfl⟩) ((apply_iff (table_iff ..) rfl).mpr ⟨out,ran,seen⟩))⟩

theorem rows_iff {slot ms h xs t} :
    Runs machine (Flow.Series.compile (row slot ms) xs) h () t ↔ Executed slot ms h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

end JsProof.Test262.RegExpParts.PartsFlow
