import Test262FunctionScriptLengthTest
import ObjectEffects

/-! Every successful script transition is justified by the operational judgments. Failed sloppy writes retain their input heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionScriptLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (lengthKey infoName parent fresh capture)

theorem stepped {s c t} (ok : step s c = some t) : Step s c t := by
  cases c with
  | factory ps =>
    obtain ⟨_,single,r⟩ := Assign.bind_some_iff.mp ok
    cases r
    exact .factory (guarded single)
  | bind decl x init =>
    obtain ⟨_,scope,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,u⟩,made,r⟩ := Assign.bind_some_iff.mp r
    cases r
    exact .bind (guarded scope) (created made) (bound u i x)
  | save decl x =>
    obtain ⟨_,scope,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,recv,r⟩ := Assign.bind_some_iff.mp r
    obtain ⟨⟨_,_⟩,saved,r⟩ := Assign.bind_some_iff.mp r
    cases r
    exact .save (guarded scope) (loaded recv) (FunctionStorage.captured saved)
  | drop x =>
    obtain ⟨⟨_,_⟩,got,r⟩ := Assign.bind_some_iff.mp ok
    cases r
    exact .drop (examined got)
  | write x n =>
    obtain ⟨⟨_,_⟩,recv,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨b,_⟩,put,r⟩ := Assign.bind_some_iff.mp r
    cases r
    have p := FunctionSurface.written put
    refine .write (loaded recv) p rfl ?_
    intro bad
    cases bad
    exact p.reject_preserves
  | define x n cfg =>
    obtain ⟨⟨_,_⟩,recv,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,edit,r⟩ := Assign.bind_some_iff.mp r
    cases r
    exact .define (loaded recv) (FunctionSurface.defined edit)
  | test x e =>
    obtain ⟨⟨_,_⟩,got,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,same,r⟩ := Assign.bind_some_iff.mp r
    cases r
    exact .test (examined got) ((Test262.Properties.same_iff _ _).mp (guarded same))

end JsProof.Test262.FunctionScriptLength
