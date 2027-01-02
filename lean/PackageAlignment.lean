import PackagePruneBridge
import PackagePairing
import PackageSearch

/-!
Two byte sequences are bound in a single replay. The source inventory
carries contracts. The emitted file supplies only declarations, export
names and code. The proposal chooses a table. The kernel independently
checks the table against the two ASTs and both public surfaces.
-/
set_option backward.match.sparseCases false

namespace JsProof.Package

structure Output where
  subpath : String
  file : String
  source : String
  deriving Lean.ToExpr

structure Alignment where
  output : Output
  names : PackageRename.Table
  bundle : Image
  deriving Lean.ToExpr

def readOutput (raw : String) : Result Output := do
  let .arr [.str subpath,.str file,.str source] ← Contract.parseJson raw
    | reject "invalid-output" "expected a subpath, file name and source"
  return ⟨subpath,file,source⟩

def align (image : Image) (raw : String) : Result Alignment := do
  let o ← readOutput raw
  let names ← Pairing.infer image o.subpath o.file o.source
  let bundle ← PackagePrune.compare image o.subpath o.file o.source names
  return ⟨o,names,bundle⟩

structure Compared (i : Image) (raw : String) (a : Alignment) : Prop where
  bytes : readOutput raw = .ok a.output
  programs : PackagePrune.Bound i a.output.subpath a.output.file a.output.source a.names a.bundle

open Lean (Json toJson)

def comparedEcho (raw : String) (i : Image) (e : Linked.Evidence)
    (text : String) (alignment : Alignment) : Json :=
  (echo raw i e).setObjVal! "comparison" (Json.mkObj [
    ("input",.str text),
    ("bindings",toJson alignment.names),
    ("omitted",toJson (i.graph.program.filterMap fun f =>
      if (alignment.names.lookup f.name).isNone then some f.name else none)),
    ("publicApi",toJson (alignment.bundle.api.map API.json))])

end JsProof.Package
