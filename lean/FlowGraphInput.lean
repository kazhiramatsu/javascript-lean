import FlowSpecs
import Lean.Elab.Term
import Test262Reflexivity

/-!
The host substitutes only the number of files and fixed, indexed
include_str expressions. File names and program text remain data. The
reifier proposes an image. Reduction rechecks parsing and linking from
every included file before any user theorem is consumed.
-/
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

namespace FlowInput

def files : List JsProof.Flow.Graph.File := [
  ⟨include_str "module.txt", include_str "source.mjs"⟩
  -- DEPENDENCIES
]

elab "flowImage%" count:num : term => do
  let mut sources : Array JsProof.Flow.Graph.File :=
    #[⟨← IO.FS.readFile "module.txt", ← IO.FS.readFile "source.mjs"⟩]
  for i in [:count.getNat] do
    sources := sources.push ⟨← IO.FS.readFile s!"name{i}.txt", ← IO.FS.readFile s!"file{i}.mjs"⟩
  match JsProof.Flow.Graph.link sources.toList with
  | .ok graph => return Lean.toExpr graph
  | .error d => throwError "{d.code} {d.message} at byte {d.offset.getD 0}"

def image : JsProof.Flow.Graph.Image := flowImage% 0
def program := image.code

theorem binding : JsProof.Flow.Graph.link files = .ok image := by kernel_rfl

end FlowInput
