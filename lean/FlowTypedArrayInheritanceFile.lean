import FlowTypedArrayInheritanceScript

/-!
One source proof covers both Float16Array configurations. Prototype
queries work for every key projection. Helper traces include the full
ordered constructor list and retain inherited getter safety.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayInheritanceComposition
open Objects TypedArrays TypedArrayFamily TypedArrayInheritance Flow.Linear
open TypedArrayProperties (propertyKey)
open DataViewFlow (Trace)
variable {kind : Element} {s r : Side} {key : TypedArrayBrands.Member} {cb : Callback}
  {d : Descriptor} {alias : Option Subject} {f : Features} {enabled : Bool} {family : Family}
  {pr : TypedArrayInheritance.Program} {strict : Bool}


def File (p : TypedArrayInheritance.Program) : Prop :=
  ∀ f enabled k, Trace (program f enabled k p) () (report enabled p) ()

theorem file_iff : File pr ↔ Verified pr := by
  constructor
  · intro file
    exact (script_iff.mp (file ⟨false,false,false⟩ false (.named "length"))).2
  · intro verified _ _ _
    exact script_iff.mpr ⟨rfl,verified⟩

theorem passed_iff : check pr = true ↔ File pr := verified_iff.trans file_iff.symm

theorem each (file : File (.helper family cb)) (mem : family.contains kind = true) :
    cb.Holds kind := (file_iff.mp file).visits_each kind mem

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ File body

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TypedArrayInheritance.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some pr)
    (ok : check pr = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,pr,lexedWith _ bind comment tokens strict,parsed,passed_iff.mp ok⟩

end JsProof.Test262.TypedArrayInheritanceComposition
