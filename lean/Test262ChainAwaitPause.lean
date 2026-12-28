import Test262ChainFlow
import Test262AsyncEdgeComplete

/-!
Split one link of a continuous optional chain across Await. The pre-suspension GetValue and the post-suspension argument or computed index can observe different heaps. The ordinary step is recovered when the heap is unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainAwait
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open AsyncEdge (Op World Driver Execution Transition)

structure Saved where
  ref : Place
  base : V

section
variable {S K A : Type}

def prepare (ops : Ops S K A) (h : Heap S) (p : Place) (optional : Bool) :
    Option (Saved × Heap S) := do
  guard (p.cutOff = false)
  let (.normal v,t) ← load ops h p | none
  guard ((optional && nullish v) = false)
  pure (⟨p,v⟩,t)

def resume (ops : Ops S K A) (h : Heap S) (s : Saved) (a : Action K A) :=
  perform ops s.ref s.base h a

theorem prepared {ops : Ops S K A} {h p optional saved t} :
    prepare ops h p optional = some (saved,t) ↔
      p.cutOff = false ∧ saved.ref = p ∧ load ops h p = some (.normal saved.base,t) ∧
      (optional && nullish saved.base) = false := by
  constructor
  · intro ok
    obtain ⟨_,cut,ok⟩ := unpack ok
    obtain ⟨⟨c,u⟩,got,ok⟩ := unpack ok
    cases c with
    | typeError | throwValue => cases ok
    | normal v =>
      obtain ⟨_,present,eq⟩ := unpack ok
      cases eq
      exact ⟨allowed cut,rfl,got,allowed present⟩
  · rintro ⟨cut,rfl,got,present⟩
    exact repack (permit cut) (repack got (repack (permit present) rfl))

theorem resume_same {ops : Ops S K A} {h p optional saved t}
    (ok : prepare ops h p optional = some (saved,t)) (a : Action K A) :
    resume ops t saved a = step ops h p (.next optional a) := by
  obtain ⟨cut,ref,got,empty⟩ := prepared.mp ok
  rw [step,cut]
  change _ = chain (load ops h p) _
  rw [got]
  change _ = if optional && nullish saved.base then _ else perform ops p saved.base t a
  rw [empty,resume,ref]
  rfl

/-- The property read takes place only before suspension. Any later heap
can be used. In particular writes to the callee property cannot replace
the already captured function or receiver while awaiting arguments. -/
theorem retains {ops : Ops S K A} {h base key receiver optional saved t}
    (ok : prepare ops h (.property base key receiver) optional = some (saved,t))
    {args actual u w} (obtained : ops.arguments u args = some (.normal actual,w)) :
    ops.read h base key receiver = some (.normal saved.base,t) ∧
    resume ops u saved (.apply args) =
      chain (ops.invoke w saved.base receiver actual)
        (fun result z => some (.normal (.value result),z)) := by
  obtain ⟨_,ref,got,_⟩ := prepared.mp ok
  refine ⟨got,?_⟩
  rw [resume,perform,ref,obtained]
  rfl

theorem key_after {ops : Ops S K A} {h p optional saved t}
    (ok : prepare ops h p optional = some (saved,t))
    {raw k u w} (obtained : ops.index u raw = some (.normal k,w)) :
    load ops h p = some (.normal saved.base,t) ∧
    resume ops u saved (.index raw) = some (.normal (.property saved.base k saved.base),w) := by
  refine ⟨(prepared.mp ok).2.2.1,?_⟩
  rw [resume,perform,obtained]
  rfl

theorem poison_skipped (ops : Ops S K A) (h : Heap S) (name poison : K) :
    run ops h (.value .undef) [.next true (.index poison)] = some (.normal .undef,h) ∧
    run ops h (.value .undef) [.next true (.index name),.next false (.index poison)] =
      some (.normal .undef,h) := ⟨rfl,rfl⟩

end

end JsProof.Test262.ChainAwait
