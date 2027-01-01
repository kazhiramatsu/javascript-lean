import FlowClassAccessMachine
import Test262ComputedAccessSelect

/-! Traverse the prototype chain once. Inspect the actual selected
    half of the accessor and verify the closure identity before dispatch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedAccess.AccessFlow
open Objects (ObjectId Key Found Descriptor)
open ComputedOrder (Atom)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess

variable {f : Layout} {h t : Store}

def pick (f : Layout) (self : ObjectId) (k : Key)
    (setter : Bool) (code : Code) : Command ObjectId :=
  .read fun s =>
    (Flow.OrdinaryAccess.lookup self k s.nodes.length).bind fun result =>
    (fetch result).bind fun hit =>
    (fetch (candidate setter hit.descriptor)).bind fun id =>
      require (hit = f.accessor setter id) (.read fun table =>
        require (Classes.lookup id table.extra.closures = some code) (.done id))

theorem pick_iff {self k setter code id} :
    Runs machine (pick f self k setter code) h id t ↔
      Selected f h self k setter code id ∧ h = t := by
  rw [pick,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,search,rest⟩
    obtain ⟨found,rfl⟩ := unchanged.mp search
    obtain ⟨_,_,got,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,rfl⟩ := fetched.mp got
    obtain ⟨_,_,chosen,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,rfl⟩ := fetched.mp chosen
    rw [required,Runs.read_iff,required,Runs.done_iff] at rest
    obtain ⟨rfl,bound,rfl,rfl⟩ := rest
    exact ⟨⟨Objects.search_iff.mpr found,bound⟩,rfl⟩
  · rintro ⟨⟨found,bound⟩,rfl⟩
    have choose : candidate setter (f.accessor setter id).descriptor = some id := by
      cases setter <;> rfl
    exact ⟨_,_,unchanged.mpr ⟨found.run,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,fetched.mpr ⟨rfl,rfl⟩,Runs.bind_iff.mpr
        ⟨_,_,fetched.mpr ⟨choose,rfl⟩,required.mpr
          ⟨rfl,.read (required.mpr ⟨bound,.done ..⟩)⟩⟩⟩⟩

theorem read_call {self k expected id} (found : Selected f h self k false (.read expected) id) :
    Runs machine (fire id (.object self) []) h
      (.normal (value expected)) (push h id (.object self) []) := by
  apply (dispatch ..).mpr
  dsimp only [invoke]
  rw [found.2]

theorem write_call {self k id} (found : Selected f h self k true .touch id) (v : Objects.Value) :
    Runs machine (fire id (.object self) [v]) h
      (.normal .undef) (touched h id (.object self) v) := by
  apply (dispatch ..).mpr
  dsimp only [invoke]
  rw [found.2]

end JsProof.Test262.ComputedAccess.AccessFlow
