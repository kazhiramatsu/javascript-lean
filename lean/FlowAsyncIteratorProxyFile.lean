import FlowAsyncIteratorProxyReset
import Test262AsyncIteratorProxy

/-! The first trial is silent and the second reports exactly once.
Both traces preserve every proxy event in the supplied order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorProxyComposition
open AsyncIteratorProxy
open AsyncIteratorCopy (World Ready Handler listen delivered success nextSync withHeap start plan convert)
open AsyncIteratorCopyComposition (Action)
open AsyncIteratorObserve (logId freshLog ArrayContents)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)

def Passed (p : AsyncIteratorProxy.Program) : Prop :=
  p.array.reset = true ∧ p.arrayLike.reset = false ∧
    ∃ left h log right, Segment freshLog p.array left ∧ Clear left.extra.ready.heap h ∧
      h.node logId = some log ∧ Segment log p.arrayLike right

theorem passed_iff {p : AsyncIteratorProxy.Program} : Passed p ↔ AsyncIteratorProxy.Passed p := by
  constructor
  · rintro ⟨a,b,l,h,log,r,first,clean,read,next⟩
    have same := Option.some.inj (read.symm.trans clean.post.1)
    subst log
    exact ⟨⟨a,l,segment_iff.mp first,fun _ => ⟨h,clear_iff.mp clean⟩⟩,
      ⟨b,r,segment_iff.mp next,fun e => nomatch e⟩⟩
  · rintro ⟨⟨a,l,first,post⟩,⟨b,r,next,_⟩⟩
    obtain ⟨h,done⟩ := post rfl
    exact ⟨a,b,l,h,freshLog,r,segment_iff.mpr first,clear_iff.mpr done,
      (cleared done).1,segment_iff.mpr next⟩

theorem Passed.logs {p : AsyncIteratorProxy.Program} (ok : Passed p) :
    ∃ left h right, Segment freshLog p.array left ∧ Clear left.extra.ready.heap h ∧
      h.node logId = some freshLog ∧ Segment freshLog p.arrayLike right ∧
      left.extra.calls = [] ∧
      ArrayContents left.extra.ready.heap logId (p.array.events.map Datum.text) ∧
      right.extra.calls = [[]] ∧
      ArrayContents right.extra.ready.heap logId (p.arrayLike.events.map Datum.text) := by
  obtain ⟨a,b,l,h,log,r,first,clean,read,next⟩ := ok
  have same := Option.some.inj (read.symm.trans clean.post.1)
  subst log
  obtain ⟨_,_,_,reports,_,_,obs⟩ := (segment_iff.mp first).outcome
  obtain ⟨_,_,_,done,_,_,events⟩ := (segment_iff.mp next).outcome
  rw [a] at reports
  rw [b] at done
  exact ⟨l,h,r,first,clean,read,next,reports,obs,done,events⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncIteratorProxy.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,tokens,read,ok⟩
    exact ⟨ts,p,tokens,read,passed_iff.mp ok⟩
  · rintro ⟨ts,p,tokens,read,ok⟩
    exact ⟨ts,p,tokens,read,passed_iff.mpr ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : AsyncIteratorProxy.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (AsyncIteratorProxy.passBoth bind comment lex read checked mode)

end JsProof.Test262.AsyncIteratorProxyComposition
