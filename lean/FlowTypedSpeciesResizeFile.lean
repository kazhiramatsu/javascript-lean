import FlowTypedSpeciesResizeTrace
import FlowTypedCallbackInit
import Test262TypedSpeciesResize

/-! These direct constructor visits use the same actual elements as the
passthrough factory. The destination is independently resized to zero. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesResizeComposition
open TypedSpecies (Memory Began Failure original initial)
open TypedSpecies (customId resultId projected ops selection sourceBuffer outputBuffer)
open TypedSpeciesResize
open Objects.Resizable (Block Resize resized)
open Objects.TypedArrays (validate)
open Objects.DataViews (Bytes)
open Objects.SpeciesConstructor (Selected)
open TypedSpeciesComposition (edit edit_iff)
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)
variable {op : TypedSpecies.Op} {n : Nat}
variable {p : TypedSpeciesResize.Program}

theorem original_ready
    (ready : Prepared (direct a) k .passthrough le mem) :
    Prepared a.sample k .passthrough le mem := by
  have q := ready.allocated
  exact ⟨⟨q.selected,q.size,q.final,q.constructible,q.prototype,q.alignment,q.validated⟩,
    ready.length,ready.initialized,ready.host,fun impossible => by cases impossible⟩

def Visit (p : TypedSpeciesResize.Program) (le : Bool) (k : Element) :=
  ∃ mem, TypedFill.Initialized (direct p.source) k .passthrough le mem ∧
    p.bytes ≤ p.limit ∧
    Run initial (p.block mem) p.events stored (resized outputBuffer (p.block mem) 0) ∧
    TypedSpeciesMinimum.Failed p.source k .passthrough le mem p.method.action p.count

theorem visit_iff : Visit p le k ↔
    ∃ mem, Prepared (direct p.source) k .passthrough le mem ∧ Rejected p k le mem := by
  constructor
  · rintro ⟨bytes,built,limit,events,failed⟩
    have ready := TypedFill.initialized_iff.mp built
    obtain ⟨scheduled,positive⟩ := (TypedSpeciesMinimum.failed_iff (original_ready ready)).mp failed
    have reserved := prepared (p := p) limit k bytes
    exact ⟨bytes,ready,{reserved with order := run_iff.mp events},TypedSpecies.lookup _ _,
      scheduled,TypedSpeciesMinimum.selected,TypedSpeciesMinimum.constructed _,
      TypedSpeciesMinimum.reason_iff.mpr positive,
      TypedSpeciesMinimum.insufficient_iff.mpr positive⟩
  · rintro ⟨bytes,ready,rejected⟩
    exact ⟨bytes,TypedFill.initialized_iff.mpr ready,rejected.buffer.reserved,
      run_iff.mpr rejected.buffer.order,(TypedSpeciesMinimum.failed_iff (original_ready ready)).mpr
        ⟨rejected.schedule,TypedSpeciesMinimum.insufficient_iff.mp rejected.thrown⟩⟩

def Passed (p : TypedSpeciesResize.Program) :=
  ∀ (flags : Features), flags.direct = [.passthrough] ∧ ∀ half le,
    Visits (Visit p le) (p.source.family.elements half)

theorem passed_iff : Passed p ↔ TypedSpeciesResize.Passed p :=
  ⟨fun all flags => ⟨(all flags).1,fun half le => visits_iff.mpr fun k member =>
      visit_iff.mp (visits_iff.mp ((all flags).2 half le) k member)⟩,
    fun all flags => ⟨(all flags).1,fun half le => visits_iff.mpr fun k member =>
      visit_iff.mpr (visits_iff.mp ((all flags).2 half le) k member)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSpeciesResize.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedSpeciesResize.Tokens}
    {p : TypedSpeciesResize.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedSpeciesResize.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedSpeciesResizeComposition
