/- Appended to the same checked package theorem in a paired replay. -/
set_option maxHeartbeats 24000000

namespace CheckedEmission

open CheckedPackage

def text := include_str "emission.json"

elab "emission%" : term => do
  let .ok src := Package.link (← IO.FS.readFile "graph.json")
    | throwError "cannot recover checked package"
  match Package.align src (← IO.FS.readFile "emission.json") with
  | .ok a => return Lean.toExpr a
  | .error d => throwError "{d.code} {d.message}"

def pair : Alignment := emission%
def code := pair.bundle
def names := pair.names
def route := pair.output.subpath
def file := pair.output.file

theorem binding : Compared image text pair :=
  ⟨rfl,PackagePrune.bound rfl⟩

theorem retained {id : String} (used : PackagePrune.Reached image route id) :
    id ∈ names.map Prod.fst :=
  PackagePrune.minimal binding.programs.prune id (PackagePrune.reachable_iff.mpr used)

theorem omitted {id : String} (missing : id ∉ names.map Prod.fst) :
    ¬PackagePrune.Reached image route id :=
  fun used => missing (retained used)

theorem original {a : API} (member : a ∈ image.api) (path : a.subpath = route) :
    ∃ b, Bridge.Match image code route file names a b :=
  binding.programs.toBundle member path

theorem emitted {b : API} (member : b ∈ code.api) :
    ∃ a, Bridge.Match image code route file names a b :=
  binding.programs.toSource member

theorem nonempty : ∃ a b, Bridge.Match image code route file names a b :=
  binding.programs.nonempty

theorem same {a b : API} (h : Bridge.Match image code route file names a b) :
    ∃ f g, Bridge.Agreement image code names a b f g :=
  binding.programs.execution h

theorem correct (pass : evidence.passed = true) {a b : API}
    (h : Bridge.Match image code route file names a b) :
    ∃ f g, Bridge.Agreement image code names a b f g ∧
      ∀ args, Typed f args → ∃ out tr tr',
        Bridge.Observation image code route names a.name f g args out tr tr' :=
  binding.programs.verified CheckedPackage.binding (CheckedPackage.result.mpr pass) h

theorem internal (pass : evidence.passed = true) {id : String} {f : JsProof.Function}
    (right : lookup code.graph.program id = some f) : Valid code.graph.program f :=
  binding.programs.valid CheckedPackage.binding (CheckedPackage.result.mpr pass) right

end CheckedEmission

#print axioms CheckedEmission.binding
#print axioms CheckedEmission.retained
#print axioms CheckedEmission.omitted
#print axioms CheckedEmission.original
#print axioms CheckedEmission.emitted
#print axioms CheckedEmission.nonempty
#print axioms CheckedEmission.same
#print axioms CheckedEmission.correct
#print axioms CheckedEmission.internal

open CheckedPackage CheckedEmission in
#eval IO.println ("data " ++ (Package.comparedEcho raw image evidence text pair).compress)
