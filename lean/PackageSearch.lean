import PackageClient
import LinkedLocation

/- Proposals are untrusted. Only the independent replay prints a report. -/
namespace JsProof.Package

open Lean (Json toJson)

def inspect (raw : String) (budget : Nat) : Json :=
  match link raw >>= (fun i => Linked.propose i.graph budget) with
  | .error d => Json.mkObj [("error", d.json)]
  | .ok e => Json.mkObj [("evidence", e.json)]

def API.json (a : API) : Json := Json.mkObj [
  ("subpath", .str a.subpath), ("module", .str a.file),
  ("name", .str a.name), ("target", .str a.target)]

def echo (raw : String) (i : Image) (e : Linked.Evidence) : Json :=
  (Linked.diagnosticEcho raw i.graph e).setObjVal! "publicApi" (toJson (i.api.map API.json))

end JsProof.Package
