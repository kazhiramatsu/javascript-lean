import Test262Enumerate

/-!
Expose the contract of every selected call from a single accepted
Script. The prefix and suffix share the actual intermediate heaps.
In particular, later observations cannot start from a reconstructed
copy of the object's earlier descriptors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {h t : World} {q : Query} {g : Goal}

theorem Ran.focus {front back : List Command}
    (steps : Ran h (front ++ .request q g :: back) t) :
    ∃ before after, Ran h front before ∧ Request before q g after ∧ Ran after back t := by
  induction front generalizing h with
  | nil =>
    cases steps with
    | next query rest => exact ⟨_,_,.done,query,rest⟩
  | cons c cs ih =>
    rw [List.cons_append] at steps
    cases steps with
    | next head tail =>
      obtain ⟨before,after,one,issued,rest⟩ := ih tail
      exact ⟨before,after,.next head one,issued,rest⟩

def Consequence (h : World) (q : Query) (g : Goal) (t : World) : Prop :=
  ∃ v start out, prepare h q g = some (v,start) ∧
    Objects.Enumerate.Enumerates ops start q.method v out ∧
     (((∃ counter, g = .throws counter) ∧ out.result = .typeError ∧ t = report q v start out) ∨
      ∃ i, out.result = .normal i ∧ Objects.Enumerate.ResultArray ops out i ∧
        finish (report q v start out) g (.normal i) = some t)

theorem Request.consequence (issued : Request h q g t) : Consequence h q g t := by
  cases mode : g.expectsThrow with
  | false =>
    obtain ⟨v,start,out,i,ready,steps,result⟩ := issued.created mode
    exact ⟨v,start,out,ready,steps,.inr ⟨i,result⟩⟩
  | true =>
    cases g with
    | throws counter =>
      obtain ⟨v,start,out,ready,steps,abrupt,endState⟩ := issued.caught
      exact ⟨v,start,out,ready,steps,.inl ⟨⟨counter,rfl⟩,abrupt,endState⟩⟩
    | _ => cases mode

def Consequences (p : Program) (t : World) : Prop :=
  ∀ front back q g, p.commands = front ++ .request q g :: back →
    ∃ before after, Ran initial front before ∧ Consequence before q g after ∧ Ran after back t

theorem Program.Success.calls {p : Program} (ok : p.Success) :
    ∃ t, p.run = some t ∧ Consequences p t := by
  obtain ⟨_,t,steps⟩ := ok
  refine ⟨t,execute_iff.mpr steps,?_⟩
  intro front back q goal source
  rw [source] at steps
  obtain ⟨before,after,left,query,right⟩ := steps.focus
  exact ⟨before,after,left,query.consequence,right⟩

theorem Pass.calls {strict : Bool} {src : String} (ok : Pass strict src) :
    ∃ ts p t, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      p.run = some t ∧ Consequences p t := by
  obtain ⟨ts,p,lex,read,good⟩ := ok
  obtain ⟨t,completed,all⟩ := good.calls
  exact ⟨ts,p,t,lex,read,completed,all⟩
end JsProof.Test262.Enumerate
