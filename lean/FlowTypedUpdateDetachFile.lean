import FlowTypedUpdateDetachRun
import FlowTypedCallbackInit
import Test262TypedArrayUpdateDetach

/-! Both byte orders and the full constructor roster. Every visit
starts with a new backing store and a false conversion marker. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayUpdateDetachComposition
open TypedArrayUpdateDetach
open Objects (Descriptor Key Object Heap)
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {c : Layout} {s t : TypedArrayWrite.State Bool} {saved next : Option Descriptor}
variable {p : TypedArrayUpdateDetach.Program} {le : Bool} {k : Element}

def Visit (p : TypedArrayUpdateDetach.Program) (le : Bool) (k : Element) :=
  ∃ mem, TypedFill.Initialized p.sample k .passthrough le mem ∧
    let a := p.sample.snapshot k .passthrough le mem
    ∀ h : Heap Bool, h.extra = false → ∃ t d, Run p (fromView a) (fromHeap a h) t d

theorem visit_iff : Visit p le k ↔ TypedArrayUpdateDetach.Visit p le k := by
  constructor
  · rintro ⟨bytes,init,ran⟩
    exact ⟨bytes,TypedFill.initialized_iff.mp init,TypedArraySetup.detach _ _,
      fun h mark => complete_iff.mp (ran h mark)⟩
  · rintro ⟨bytes,init,_,ran⟩
    exact ⟨bytes,TypedFill.initialized_iff.mpr init,fun h mark => complete_iff.mpr (ran h mark)⟩

def Verified (p : TypedArrayUpdateDetach.Program) :=
  ∀ half le, Visits (Visit p le) (p.family.elements half)

theorem verified_iff : Verified p ↔ TypedArrayUpdateDetach.Verified p :=
  ⟨fun all half le => visits_iff.mpr fun k member =>
      visit_iff.mp (visits_iff.mp (all half le) k member),
    fun all half le => visits_iff.mpr fun k member =>
      visit_iff.mpr (visits_iff.mp (all half le) k member)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedArrayUpdateDetach.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,x⟩ => ⟨a,b,ts,p,l,r,verified_iff.mp x⟩,
    fun ⟨a,b,ts,p,l,r,x⟩ => ⟨a,b,ts,p,l,r,verified_iff.mpr x⟩⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayUpdateDetach.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedArrayUpdateDetach.pass_cut bind comment tokens parsed ok strict)

end JsProof.Test262.TypedArrayUpdateDetachComposition
