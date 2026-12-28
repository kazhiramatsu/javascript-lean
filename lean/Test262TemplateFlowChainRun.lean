import Test262TemplateFlowChain

/-!
Observable consequences of chained calls. Each textual occurrence gets its own parse-node key. The global result and the final tag both refer to the initial function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFlow
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open TemplateTags (assign_read)

namespace Chain

def indexed : Nat → List Segment → List (Source Unit)
  | _,[] => []
  | n,x::xs => ⟨⟨0,0,n⟩,[x],()⟩ :: indexed (n+1) xs

theorem size (n : Nat) (xs : List Segment) : (indexed n xs).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

def execute (p : Program) : Option Unit := do
  let f ← entry p
  let (_,z) ← run machine (indexed 0 p.calls) f
  let g ← assign z.vars "result" (.object z.callee)
  guard (global g "callCount" = some (num p.count))
  guard (global g "result" = global g "tag")

structure Seen (p : Program) (f : Frame) (ids : List ObjectId) (z : Frame) (g : Object) : Prop where
  begin : entry p = some f
  called : Trace machine (indexed 0 p.calls) f ids z
  saved : assign z.vars "result" (.object z.callee) = some g
  count : global g "callCount" = some (num p.count)
  result : global g "result" = global g "tag"

def Effects (p : Program) := ∃ f ids z g, Seen p f ids z g

theorem execute_iff : execute p = some () ↔ Effects p := by
  constructor
  · intro ok
    obtain ⟨f,start,ok⟩ := unpack ok
    obtain ⟨⟨ids,z⟩,calls,ok⟩ := unpack ok
    obtain ⟨g,save,ok⟩ := unpack ok
    obtain ⟨_,count,result⟩ := unpack ok
    exact ⟨f,ids,z,g,start,(run_iff (ready start).1).mp calls,save,allowed count,allowed result⟩
  · rintro ⟨_,_,_,_,start,calls,save,count,result⟩
    exact repack start (repack ((run_iff (ready start).1).mpr calls) (repack save
      (repack (permit count) (permit result))))

theorem Seen.effects (ok : Seen p f ids z g) :
    ids.length = p.calls.length ∧ z.cursor = p.calls.length ∧
    global g "result" = some (.object f.callee) ∧
    global g "tag" = some (.object f.callee) := by
  obtain ⟨callee,n⟩ := invoked ok.called
  rw [(ready ok.begin).2.1,Nat.zero_add,size] at n
  have hit := assign_read ok.saved
  rw [callee] at hit
  exact ⟨ok.called.size.trans (size ..),n,hit,ok.result.symm.trans hit⟩

end Chain

end JsProof.Test262.TemplateFlow
