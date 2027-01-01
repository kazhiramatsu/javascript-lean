import FlowTypedDeleteBatch
import Test262TypedArrayDelete

/-! Keep the host flag separate from Script strictness. The same source
can be checked with both completion policies or just its declared one. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayDeleteComposition
open TypedArrayDelete
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {a : Snapshot} {h t : Store} {strict : Bool} {arg : Text}
variable {p : TypedArrayDelete.Program}

structure Verified (strict : Bool) (p : TypedArrayDelete.Program) : Prop where
  valid : p.sample.check = true
  runs : ∃ h, Entered p h ∧ ∀ (flags : Features) (half little : Bool) (f : Factory),
    f ∈ p.factories.options flags →
    Visits (Iteration p h strict little f) (p.sample.family.elements half)

theorem verified_iff : Verified strict p ↔ TypedArrayDelete.Verified strict p :=
  ⟨fun ⟨valid,h,init,runs⟩ => ⟨valid,h,entered_iff.mp init,fun flags half le f selected =>
      visits_iff.mpr fun k hit => iteration_iff.mp (visits_iff.mp (runs flags half le f selected) k hit)⟩,
    fun ⟨valid,h,init,runs⟩ => ⟨valid,h,entered_iff.mpr init,fun flags half le f selected =>
      visits_iff.mpr fun k hit => iteration_iff.mpr (visits_iff.mp (runs flags half le f selected) k hit)⟩⟩

def Pass (host strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.detach = host ∧ Verified strict p

theorem pass_iff {host strict : Bool} {effective : String} :
    Pass host strict effective ↔ TypedArrayDelete.Pass host strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,m,x⟩ => ⟨a,b,ts,p,l,r,m,verified_iff.mp x⟩,
    fun ⟨a,b,ts,p,l,r,m,x⟩ => ⟨a,b,ts,p,l,r,m,verified_iff.mpr x⟩⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayDelete.Program} {host strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.detach = host) (ok : check strict program = true) :
    Pass host strict (script strict src) :=
  pass_iff.mpr (TypedArrayDelete.pass_cut bind comment tokens parsed uses ok)

theorem pass_both {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayDelete.Program} {host : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.detach = host) (sloppy : check false program = true)
    (strict : check true program = true) (mode : Bool) : Pass host mode (script mode src) :=
  pass_iff.mpr (TypedArrayDelete.pass_both bind comment tokens parsed uses sloppy strict mode)

end JsProof.Test262.TypedArrayDeleteComposition
