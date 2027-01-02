import FlowTypedJoinDetachInterleave
import FlowTypedArrayFactoryDetach
import FlowTypedRangeSeries
import FlowTypedStorageIndexed
import FlowTypedCallbackInit

/-! Convert the separator, detach the resolved backing store, then
visit every original index. Each indexed read now returns undefined. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinDetachComposition
open TypedJoinDetach
open TypedJoinComposition (schedule models joined)
open TypedTransferPlans (methods methods_ok)
open Objects (Heap)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
open Values (Text)
open GeneratorMeta (V)
variable {S : Type} {a : Snapshot} {w : Witness} {e : Element} {f : Factory}
  {le : Bool} {mem : Bytes} {v : V} {out : Objects.Completion Text} {sep result : Text} {h t : Heap Nat}
open TypedArrayFactoryComposition (detachView release)
open TypedRangeComposition (Linked member member_iff Across across_iff)
open TypedFill (Initialized initialized_iff)
open TypedStorage (Indexed indexed_iff)
open Objects.TypedArrays (Capacity)
variable {p : TypedJoinDetach.Program} {l : TypedArrayStates.Layout} {n : Nat}

def Removed (l : TypedArrayStates.Layout) (n : Nat) :=
  Trace (detachView l) (.live n) () .detached

theorem removed_iff : Removed l n ↔ TypedArraySetup.Detached l n :=
  release.trans ⟨And.left,fun ok => ⟨ok,rfl⟩⟩

def readAfter (w : Witness) (le : Bool) (mem : Bytes) (_ : Unit) (c : Capacity) : Snapshot :=
  ⟨{w with capacity:=c},le,mem⟩

def AfterDetach (l : TypedArrayStates.Layout) (n : Nat) (w : Witness) (le : Bool)
    (mem : Bytes) (sep result : Text) :=
  Trace (interleave sep w ⟨w,le,mem⟩ (.live n) (detachView l) (readAfter w le mem))
    initial (.normal result) changed

theorem after_iff (host : Removed l n) :
    AfterDetach l n w le mem sep result ↔
      Executed w ⟨{w with capacity:=.detached},le,mem⟩ sep result := by
  rw [← finished_iff,Finished,AfterDetach,interleave_iff host,execute_iff]
  exact ⟨fun ok => ⟨rfl,rfl,ok⟩,fun ok => ok.2.2⟩

def Conditions (p : TypedJoinDetach.Program) (e : Element) (f : Factory) :=
  let l := p.input.sample.request.layout e f
  let n := p.input.sample.request.capacity e
  let w := p.input.sample.record e f
  Linked "join" TypedJoin.method l w.capacity ∧ Removed l n ∧
    ∀ le, ∃ mem, Initialized p.input.sample e f le mem ∧
      Indexed {w with capacity:=.detached} le mem (List.replicate p.input.cells.length .undef) ∧
      AfterDetach l n w le mem p.separator p.expected

theorem visit_iff :
    (Trace (member "join" TypedJoin.method e) () () () ∧ Conditions p e f) ↔ Visit p e f := by
  constructor
  · rintro ⟨found,link,host,all⟩
    refine ⟨member_iff.mp ⟨found,link⟩,removed_iff.mp host,fun le => ?_⟩
    obtain ⟨mem,init,seen,ran⟩ := all le
    exact ⟨mem,initialized_iff.mp init,indexed_iff.mp seen,(after_iff host).mp ran⟩
  · intro ok
    obtain ⟨found,link⟩ := member_iff.mpr ok.method
    have host := removed_iff.mpr ok.host
    refine ⟨found,link,host,fun le => ?_⟩
    obtain ⟨mem,ready,seen,done⟩ := ok.run le
    exact ⟨mem,initialized_iff.mpr ready,indexed_iff.mpr seen,(after_iff host).mpr done⟩

def Checked (p : TypedJoinDetach.Program) :=
  Across p.input.family (TypedArraySetup.factories .mutable)
    (fun e _ => member "join" TypedJoin.method e) (Conditions p)

theorem checked_iff : Checked p ↔ Passed p := across_iff (goal:=Visit p) fun _ _ => visit_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedJoinDetach.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedJoinDetach.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedJoinDetachComposition
