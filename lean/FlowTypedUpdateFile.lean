import FlowTypedUpdateTrace
import FlowTypedIndexSetup
import FlowTypedCallbackInit
import Test262TypedArrayUpdate

/-! The throwing setters are installed by ordinary definitions. In
each constructor and factory, all updates run on the newly initialized
bytes, under an arbitrary external heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayUpdateComposition
open TypedArrayUpdate
open Objects (Descriptor Key Object Heap)
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S} {saved next : Option Descriptor}
variable {p : TypedArrayUpdate.Program} {le : Bool} {f : Factory} {k : Element}

def seed (k : Key) := TypedArrayIndexComposition.define k setter false

theorem seed_iff {o u : Object} {ks : List Key} :
    Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile seed ks) o)
      (Flow.VM.start (.done ()) u) ↔ Installed o ks u := by
  rw [Flow.VM.execution_iff]
  induction ks generalizing o with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl; exact .nil
    · intro done; cases done; rfl
  | cons k ks ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,now,rest⟩
      obtain ⟨⟨n,tag⟩,_,defined⟩ := TypedArrayIndexComposition.define_iff.mp now
      exact .next tag defined (ih.mp rest)
    · intro done
      cases done with
      | next tag defined rest =>
        exact ⟨_,TypedArrayIndexComposition.define_iff.mpr
          ⟨⟨_,tag⟩,fun no => (by cases no),defined⟩,ih.mpr rest⟩

def Visit (p : TypedArrayUpdate.Program) (f : Factory) (le : Bool) (k : Element) :=
  ∃ mem, TypedFill.Initialized p.sample k f le mem ∧
    let a := p.sample.snapshot k f le mem
    ∀ (S : Type) (h : Heap S), ∃ t saved, Trace (fromView a) (fromHeap a h) none p.ops t saved

theorem visit_iff : Visit p f le k ↔ TypedArrayUpdate.Visit p f le k := by
  constructor
  · rintro ⟨bytes,init,ran⟩
    refine ⟨bytes,TypedFill.initialized_iff.mp init,?_⟩
    intro a S h
    obtain ⟨t,d,steps⟩ := ran S h
    exact ⟨t,d,trace_iff.mp steps,steps.preserves⟩
  · rintro ⟨bytes,init,ran⟩
    refine ⟨bytes,TypedFill.initialized_iff.mpr init,?_⟩
    intro a S h
    obtain ⟨t,d,steps,_⟩ := ran S h
    exact ⟨t,d,trace_iff.mpr steps⟩

structure Verified (p : TypedArrayUpdate.Program) : Prop where
  initialized : ∃ o, Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile seed p.setters) {})
    (Flow.VM.start (.done ()) o)
  runs : ∀ flags : Features, p.supported flags → ∀ half little, ∀ f ∈ p.options flags,
    Visits (Visit p f little) (p.family.elements half)

theorem verified_iff : Verified p ↔ TypedArrayUpdate.Verified p :=
  ⟨fun ⟨⟨o,init⟩,runs⟩ => ⟨⟨o,seed_iff.mp init⟩,fun flags ok half little f selected =>
      visits_iff.mpr fun k hit => visit_iff.mp (visits_iff.mp (runs flags ok half little f selected) k hit)⟩,
    fun ⟨⟨o,init⟩,runs⟩ => ⟨⟨o,seed_iff.mpr init⟩,fun flags ok half little f selected =>
      visits_iff.mpr fun k hit => visit_iff.mpr (visits_iff.mp (runs flags ok half little f selected) k hit)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedArrayUpdate.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,x⟩ => ⟨a,b,ts,p,l,r,verified_iff.mp x⟩,
    fun ⟨a,b,ts,p,l,r,x⟩ => ⟨a,b,ts,p,l,r,verified_iff.mpr x⟩⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayUpdate.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedArrayUpdate.pass_cut bind comment tokens parsed ok strict)

end JsProof.Test262.TypedArrayUpdateComposition
