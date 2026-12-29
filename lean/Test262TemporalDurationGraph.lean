import ObjectPrototypeRank
import ObjectTemporalHeap
import Test262TemporalDurationOperand

/-!
The witness for the duration fragments starts with an acyclic prototype
graph. Every constructor, conversion and arithmetic operation preserves
that invariant, for all executions admitted by the two relations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace JsProof.Test262
open Objects Objects.Temporal
open TemporalInvalid (Realm Site)
variable {S : Type} {r : Realm} {s : Site} {w t : World S} {strict helper : Bool}

namespace TemporalDurationString

def Example.level : ObjectId → Nat
  | 1 | 2 => 0
  | _ => 1

theorem Example.coherent (s : Site) : World.Coherent (realm s).prototype (world s) := by
  have graph : (world s).heap.Linked ∧ (world s).heap.Acyclic := by
    apply PrototypeRank.whole (rank := level)
    unfold world base TemporalInvalid.Example.ctor
    split <;> split <;> rfl
  refine ⟨graph.1,graph.2,?_⟩
  intro f
  change (world s).heap.Valid (some (proto s f))
  unfold proto
  split
  · exact ⟨base s,rfl⟩
  · exact ⟨{},rfl⟩

theorem Make.coherent {i x} (made : Make r w x i t) (old : World.Coherent r.prototype w) :
    World.Coherent r.prototype t := old.create made.result

theorem Converted.coherent {x d i} (conv : Converted r x d w i t) (old : World.Coherent r.prototype w) :
    World.Coherent r.prototype t := by
  cases conv with
  | string _ _ made | copy _ _ made => exact made.coherent old

theorem Invocation.coherent {e a d q out v} (call : Invocation r s e a d w q out v t)
    (old : World.Coherent r.prototype w) : World.Coherent r.prototype t := by
  cases call with
  | fromString _ conv => exact conv.coherent old
  | compare _ _ _ compared =>
    obtain ⟨_,_,_,left,right,_⟩ := compared
    exact right.coherent (left.coherent old)
  | arithmetic _ _ _ _ conv _ made => exact made.coherent (conv.coherent old)

theorem Answer.coherent {q e} (answer : Answer strict helper r s e q w t)
    (old : World.Coherent r.prototype w) : World.Coherent r.prototype t := by
  obtain ⟨_,_,_,_,_,inv,_⟩ := answer.ran
  exact inv.coherent old

theorem Runs.coherent {flag e steps} (run : Runs strict helper r s flag e w steps t)
    (old : World.Coherent r.prototype w) : World.Coherent r.prototype t := by
  induction run with
  | done => exact old
  | bind _ _ _ _ made _ ih => exact ih (made.coherent old)
  | observe answer _ _ ih => exact ih (answer.coherent old)

end TemporalDurationString

namespace TemporalDurationOperand

theorem Performed.coherent {d call x i j} (run : Performed r d w call x i j t)
    (old : World.Coherent r.prototype w) : World.Coherent r.prototype t := by
  cases run with
  | copy made conv => exact conv.conversion.coherent (made.coherent old)
  | shift _ _ one two _ _ _ _ conv _ out _ _ _ _ =>
    exact out.coherent (conv.conversion.coherent (two.coherent (one.coherent old)))

theorem Runs.coherent {p} (run : Runs strict helper r p w t) (old : World.Coherent r.prototype w) :
    World.Coherent r.prototype t := by
  obtain ⟨_,_,_,_,_,_,done,_⟩ := run.result
  exact done.coherent old

end TemporalDurationOperand

namespace TemporalDurationString

def Certified (helper strict : Bool) (src : String) :=
  Pass helper strict src ∧
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
    ∃ r, ∃ w t : World Unit, TemporalDurationString.Ambient r p.site w ∧
      World.Coherent r.prototype w ∧ Runs strict helper r p.site false [] w p.steps t ∧ World.Coherent r.prototype t

theorem certify {src : String} (proof : Pass helper strict src) : Certified helper strict src := by
  refine ⟨proof,?_⟩
  obtain ⟨ts,p,lex,syntaxOk,_,run⟩ := proof
  have start := TemporalDurationString.Example.coherent p.site
  have ready := TemporalDurationString.Example.ambient p.site
  obtain ⟨t,exec,_⟩ := run _ _ ready
  exact ⟨_,_,lex,syntaxOk,_,_,t,ready,start,exec,exec.coherent start⟩

end TemporalDurationString

namespace TemporalDurationOperand

def Certified (helper strict : Bool) (src : String) :=
  Pass helper strict src ∧
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
    ∃ r, ∃ w t : World Unit, TemporalDurationString.Ambient r p.call.site w ∧
      World.Coherent r.prototype w ∧ Runs strict helper r p w t ∧ World.Coherent r.prototype t

theorem certify {src : String} (proof : Pass helper strict src) : Certified helper strict src := by
  refine ⟨proof,?_⟩
  obtain ⟨ts,p,lex,syntaxOk,_,run⟩ := proof
  have start := TemporalDurationString.Example.coherent p.call.site
  have ready := TemporalDurationString.Example.ambient p.call.site
  obtain ⟨t,exec,_⟩ := run _ _ ready
  exact ⟨_,_,lex,syntaxOk,_,_,t,ready,start,exec,exec.coherent start⟩

end TemporalDurationOperand

end JsProof.Test262
