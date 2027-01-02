import FlowTypedOwnDetachWalk
import FlowTypedStorageGetter
import FlowTypedSetStoreHistory
import FlowTypedCtorNewData
import FlowTypedArrayFactoryDetach

/-! Execute the direct constructor, perform the buffer getter on the
derived receiver, detach the observed backing store and run the concrete
for-in projection with the incrementing body before testing the count. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnDetachComposition
open TypedOwnDetach
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element)
open TypedArrayStates (Layout bufferId)
open Flow.Linear (Code)
open DataViewFlow (Trace)
open Flow.ForInLoop (Completed walk completed_iff)
variable {p : TypedOwnDetach.Program} {e : Element} {l : Layout} {n : Nat}
open TypedArrayFactoryComposition (build build_iff actual detachView release followed)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
open TypedArrayFamily (projection address)
open TypedArrayInstances (Getter)
open Flow.ForInLoop (walk)
open Objects.ForIn (start)

def run (p : TypedOwnDetach.Program) (e : Element) : Code Unit Unit :=
  let l : Layout := ⟨e,0,some p.size⟩
  let n := p.size * e.bytes
  let holder := TypedArrayFamily.projection e .prototype Getter.buffer.key
  (assertResult (build (.direct p.size) e .passthrough)
    (actual (.direct p.size) e .passthrough)).bind fun _ =>
    (executeAt (TypedStorage.getter l (.live n) .buffer (fun _ _ _ s => (.typeError,s)))
      holder (.normal (.object bufferId)) holder).bind fun _ =>
    (executeAt (detachView l) (.live n) () .detached).bind fun _ =>
    (executeAt (walk add 12 (start 0)) TypedOwnDetach.projection [] TypedOwnDetach.projection).bind
      fun _ => expect (TypedOwnDetach.projection.extra = p.expected)

def Side (p : TypedOwnDetach.Program) (e : Element) :=
  let l : Layout := ⟨e,0,some p.size⟩
  let n := p.size * e.bytes
  TypedStorage.Returned l (.live n) .buffer (.object bufferId) ∧ EmptyView l n

theorem observed_iff :
    Trace (run p e) () () () ∧ Side p e ↔ Observed p e := by
  dsimp only [run,Side]
  rw [followed,assert_iff,build_iff,and_iff_left rfl,followed,executeAt_iff,
    followed,executeAt_iff,release,and_iff_left rfl,followed,executeAt_iff,counted_iff,
    expect_iff,empty_iff]
  constructor
  · rintro ⟨⟨made,_,detach,body,count⟩,buffer,quiet⟩
    exact ⟨made,TypedStorage.returned_iff.mp buffer,detach,quiet,body,count⟩
  · intro ok
    have read := TypedStorage.returned_iff.mpr ok.buffer
    exact ⟨⟨ok.made,read _,ok.detach,ok.run,ok.counter⟩,read,ok.none⟩

def Checked (p : TypedOwnDetach.Program) :=
  TypedOwnComposition.Direct p.family (run p) (Side p)

theorem checked_iff : Checked p ↔ Passed p :=
  TypedOwnComposition.direct_iff (goal:=Observed p) (fun _ => observed_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedOwnDetach.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedOwnDetach.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedOwnDetachComposition
