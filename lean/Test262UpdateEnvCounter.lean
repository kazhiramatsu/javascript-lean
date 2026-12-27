import Test262UpdateEnv

/-!
Connect the optimized numeric count++ in the shared environment
harness to the same ToNumeric and PutValue rules as the main update.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Env (Record Context)
open CompoundEnv (Outer initial property create callback context referenceError referenceMatch
  increment require_eq)

def counter : Update.Target := ⟨"count",[]⟩
def post : Operation := ⟨.inc,.after⟩

theorem increment_executes {h t : World} (ok : increment h = some t) :
    ∃ old : Number, ObjectBox.lookup h "count" = some (.primitive (.number old)) ∧
      Objects.Update.Executes (Update.actions counter) post h
        (.normal (.primitive (.number old)),t) := by
  unfold increment at ok
  obtain ⟨v,read,ok⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number n =>
      obtain ⟨z,add,finish⟩ := unpack ok
      cases finish
      refine ⟨n,read,Objects.Update.normal_iff.mpr
        ⟨.cell "count",h,.cell "count",.primitive (.number n),h,.primitive (.number n),
        h,.primitive (.number z),?_,?_,?_,?_,?_,rfl⟩⟩
      · change (do let ref ← Update.target h counter; return (Objects.Completion.normal ref,h)) = _
        rw [Update.target,counter]
        dsimp only
        rw [read]; rfl
      · change (do let v ← ObjectBox.lookup h "count"; return (Objects.Completion.normal (Update.Ref.cell "count",v),h)) = _
        rw [read]; rfl
      · exact Objects.Compound.convert_iff.mp rfl
      · change Objects.Update.adjust Compound.ArithmeticNumber.sum .inc
          (.primitive (.number n)) = _
        rw [Objects.Update.adjust,Objects.Update.Direction.one,add]
        rfl
      · change Compound.write h "count" _ = _
        rw [Compound.write,read]; rfl
    | _ => cases ok
  | _ => cases ok

theorem Deleted.Passed.counter {trial : Deleted} {last : World} (ok : trial.Passed last) :
    ∃ start error u before after,
      Objects.Update.Executes (Update.actions counter) post trial.target.before
        (.normal (.primitive (.number before)),start) ∧
      (trial.plan start).Executed (.throwValue error,u) ∧
      referenceMatch u error = true ∧
      Objects.Update.Executes (Update.actions counter) post u
        (.normal (.primitive (.number after)),last) ∧
      ObjectBox.lookup last "count" = some trial.expected := by
  obtain ⟨start,error,u,failed,caught,first,last,count,_⟩ := ok.at_write
  obtain ⟨before,_,pre⟩ := increment_executes first
  obtain ⟨after,_,done⟩ := increment_executes last
  exact ⟨_,_,_,_,_,pre,failed,caught,done,count⟩
end JsProof.Test262.UpdateEnv
