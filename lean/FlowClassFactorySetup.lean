import FlowClassFactoryConstruct

/-! Construction and inheritance share a single frame. No reinitialization occurs between the prototype write and the new expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Values (Datum)
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (World getter)
open StringScripts.StringFlow (V allocate)
open StringCalls (remember)

def build (b : Build) : Code Unit :=
  (prepare b).bind fun fn =>
  (install b fn).bind fun _ => construct b fn

theorem build_iff {b h f} : Runs machine (build b) (fresh h) () f ↔ Prepared b h f := by
  rw [build,Runs.bind_iff]
  constructor
  · rintro ⟨fn,_,first,rest⟩
    obtain ⟨w,ready,made,ds,rfl⟩ := prepare_iff.mp first
    obtain ⟨_,loan,transfer,later⟩ := Runs.bind_iff.mp rest
    obtain ⟨bind₁,parent,x,read,write⟩ := install_iff.mp transfer
    obtain ⟨bind₂,i,y,done,alloc,ran,publish⟩ := construct_iff.mp later
    exact ⟨fn,w,ready,parent,x,loan,i,y,done,made,ds,bind₁,read,write,bind₂,alloc,ran,publish⟩
  rintro ⟨fn,w,ready,parent,x,loan,i,y,done,made,ds,bind₁,read,write,bind₂,alloc,ran,publish⟩
  exact ⟨fn,_,prepare_iff.mpr ⟨w,ready,made,ds,rfl⟩,
    .bind (install_iff.mpr ⟨bind₁,parent,x,read,write⟩)
      (construct_iff.mpr ⟨bind₂,i,y,done,alloc,ran,publish⟩)⟩

end JsProof.Test262.StringFactory.FactoryFlow
