import FlowClassStringSplitProbeRow

/-! Carry the full history of allocated result identities across
    every cut. Joining two traces preserves both that history and the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitProbe.ProbeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine expectTrue Confirms effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect args_effect asText)
open StringSplit (splitFn splitKey Created)
open StringSplit.SplitFlow (load load_effect lookup_iff setup collect)

def series (r : V) (prior : List ObjectId) : List Call → Code (List ObjectId)
  | [] => .done prior
  | c :: more => (row r prior c).bind fun i => series r (i :: prior) more

def Trace (r : V) (prior : List ObjectId) (xs : List Call) (h : World)
    (ids : List ObjectId) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (series r prior xs) h)
    (Flow.VM.start (.done ids) t)

theorem nil_iff {r prior h ids t} : Trace r prior [] h ids t ↔ ids = prior ∧ t = h := by
  rw [Trace,Flow.VM.execution_iff,series]
  exact ⟨fun done => by cases done; exact ⟨rfl,rfl⟩,fun ⟨rfl,rfl⟩ => .done⟩

theorem cons_iff {r prior c xs h ids t} : Trace r prior (c::xs) h ids t ↔
    ∃ i w, One r prior c h i w ∧ Trace r (i::prior) xs w ids t := by
  rw [Trace,Flow.VM.execution_iff,series,Runs.bind_iff]
  exact ⟨fun ⟨i,w,first,last⟩ => ⟨i,w,row_iff.mp first,Flow.VM.execution_iff.mpr last⟩,
    fun ⟨i,w,first,last⟩ => ⟨i,w,row_iff.mpr first,Flow.VM.execution_iff.mp last⟩⟩

theorem append {r prior xs ys h ids t} : Trace r prior (xs ++ ys) h ids t ↔
    ∃ middle w, Trace r prior xs h middle w ∧ Trace r middle ys w ids t := by
  induction xs generalizing h prior with
  | nil =>
    rw [List.nil_append]
    refine ⟨fun ran => ⟨_,_,nil_iff.mpr ⟨rfl,rfl⟩,ran⟩,?_⟩
    rintro ⟨_,_,empty,tail⟩
    obtain ⟨rfl,rfl⟩ := nil_iff.mp empty
    exact tail
  | cons c xs ih =>
    rw [List.cons_append,cons_iff]
    constructor
    · rintro ⟨i,u,head,tail⟩
      obtain ⟨middle,w,l,r⟩ := ih.mp tail
      exact ⟨middle,w,cons_iff.mpr ⟨i,u,head,l⟩,r⟩
    rintro ⟨middle,w,l,r⟩
    obtain ⟨i,u,head,tail⟩ := cons_iff.mp l
    exact ⟨i,u,head,ih.mpr ⟨middle,w,tail,r⟩⟩

theorem trace_iff {r prior xs h t} :
    (∃ ids, Trace r prior xs h ids t) ↔ Ran r prior xs h t := by
  induction xs generalizing h prior with
  | nil =>
    constructor
    · rintro ⟨_,ran⟩
      cases (nil_iff.mp ran).2
      exact .nil
    intro ran
    cases ran
    exact ⟨_,nil_iff.mpr ⟨rfl,rfl⟩⟩
  | cons c xs ih =>
    constructor
    · rintro ⟨ids,ran⟩
      obtain ⟨_,_,⟨_,_,_,a,b,d,tag,ok⟩,tail⟩ := cons_iff.mp ran
      exact .cons a b d tag ok (ih.mp ⟨ids,tail⟩)
    intro ran
    cases ran with
    | cons a b d tag ok tail =>
      obtain ⟨ids,rest⟩ := ih.mpr tail
      exact ⟨ids,cons_iff.mpr ⟨_,_,⟨_,_,_,a,b,d,tag,ok⟩,rest⟩⟩

end JsProof.Test262.StringSplitProbe.ProbeFlow
