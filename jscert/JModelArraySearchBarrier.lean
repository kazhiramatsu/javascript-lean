import JModelArraySearchTrace
import Test262ArrayProbes

/-!
Compare both executions from one installed receiver. In each case
replay exactly the misses preceding the decisive probe. Sloppy mode
reaches the fixed element. The strict control terminates inside the
getter without losing its earlier length update.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SearchBarrier
open Test262 Test262.ArrayProbes SearchWalk
open GeneratorMeta (key num)
open IteratorCells.Id (source control)
open ArrayBarrier (Phase Snapshot base)
open ArrayHost (methodName methodRef)
open Objects.ArraySearch (Trail)
variable {p : ArrayProbes.Program} {a b : Trail Phase}

def Stop (p : ArrayProbes.Program) (h : ArrayBarrier.Memory) (strict : Bool) (tr : Trail Phase) :=
  ∃ q t prior pos, Start (base p.defs strict) h p.request (.normal q) t ∧
    Series.Path (Miss q) t (positions 0 pos) prior ∧ pos < q.window.count ∧
    if strict then p.defs.trigger = q.window.index pos ∧ Read q prior pos .typeError tr.heap
    else p.defs.fixed = q.window.index pos ∧ ∃ v,
      Read q prior pos (.normal (some v)) tr.heap ∧
      Objects.ArraySearch.equal q.method v q.needle = true

def Seen (p : ArrayProbes.Program) (a b : Trail Phase) :=
  ∃ h, p.setup = some h ∧
    Objects.Get (ArrayBarrier.call p.defs false) h source (key (methodName p.method)) (.object source)
      h.nodes.length (.normal (.object (methodRef p.method)),h) ∧
    Replay (base p.defs false) h p.request a ∧ normal p a = true ∧
    Replay (base p.defs true) h p.request b ∧ ArrayProbes.rejected p b = true ∧
    Stop p h false a ∧ Stop p h true b

theorem seen_iff : Seen p a b ↔ Complete p a b := by
  constructor
  · rintro ⟨h,start,get,first,hit,last,caught,_⟩
    exact ⟨h,start,get,replay_iff.mp first,hit,replay_iff.mp last,caught⟩
  · intro complete
    obtain ⟨u,q,t,prior,pos,v,setup,ready,miss,inRange,fixed,read,match_⟩ :=
      successful_match complete
    obtain ⟨w,r,s,live,n,other,init,skipped,inside,trigger,failed⟩ := strict_trigger complete
    obtain ⟨h,start,get,first,hit,last,caught⟩ := complete
    have left := Option.some.inj (setup.symm.trans start)
    have right := Option.some.inj (other.symm.trans start)
    subst u w
    obtain ⟨_,l,pre⟩ := prefix_iff.mp miss
    obtain ⟨_,r',before⟩ := prefix_iff.mp skipped
    rw [Nat.zero_add] at l r'
    cases l; cases r'
    exact ⟨h,start,get,replay_iff.mpr first,hit,replay_iff.mpr last,caught,
      ⟨q,t,prior,_,start_iff.mpr ready,pre,inRange,fixed,v,read_iff.mpr read,match_⟩,
      ⟨r,s,live,_,start_iff.mpr init,before,inside,trigger,read_iff.mpr failed⟩⟩

theorem retained (ok : Seen p a b) :
    ∃ (s : Snapshot) (o : Objects.Object), a.heap.extra = .consumed s ∧ s.n = p.defs.requested ∧
      s.after.node source = some o ∧ Objects.Arrays.lengthOf o = some (p.defs.fixed+1,true) ∧
      o.own (Objects.Assign.indexKey p.defs.fixed) = some (.accessor (some control) none true false) ∧
      (∀ m : Objects.Arrays.SetLength.Methods Unit,
        Objects.Arrays.SetLength.Invoked m source (.assign false (num s.n)) s.before
          (.normal (num s.n),s.after) ∧
        Objects.Arrays.SetLength.Invoked m source (.assign true (num s.n)) s.before (.typeError,s.after)) ∧
      b.result = .typeError ∧ b.keys.getLast? = some p.defs.trigger :=
  partial_effect (seen_iff.mp ok)

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Option Bool}
    {strict : Bool} {src : String} :
    Pass mode strict src ↔ mode = some strict ∧ strict = false ∧ Accepted sys s lexAll parse strict src
      (fun p => mode = some false ∧ ∃ a b, Seen p a b) :=
  and_congr_right fun _ => and_congr_right fun _ => Series.file fun _ =>
    and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => seen_iff.symm

end JsProof.JSCert.Registered.SearchBarrier
