import PackageEmitted
import PackageSource
import LinkedLaws

/-!
The distribution boundary consists of every public name of every
exported module. A single bundled file has one root and no imports.
A package can expose several names for the same function and several
routes to the same file. Its program still contains each function once.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Package

open Linked

abbrev Routes := List (String × String)

structure API where
  subpath : String
  file : String
  name : String
  target : String
  deriving Lean.ToExpr, Repr

structure Image where
  routes : Routes
  units : List SourceUnit
  graph : Graph
  deriving Lean.ToExpr, Repr

def namesFor (route : String × String) (u : SourceUnit) : List API :=
  if u.body.file == route.2 then
    u.names.map fun (name,id) => ⟨route.1,route.2,name,qualify route.2 id⟩
  else []

def surface (routes : Routes) (units : List SourceUnit) : List API :=
  routes.flatMap fun r => units.flatMap (namesFor r)

def Image.api (i : Image) := surface i.routes i.units

-- Resolve the requested *public* name first. Merely marking a declaration
-- as exported would also expose its old name after an export rename.
private def translate (units : List SourceUnit) (edge : Import) : Result Import := do
  let some u := units.find? (·.body.file == edge.file)
    | reject "missing-module" edge.file edge.offset
  let some id := u.names.lookup edge.imported
    | reject "missing-export" (qualify edge.file edge.imported) edge.offset
  return {edge with imported := id}

private def compile (units : List SourceUnit) (u : SourceUnit) : Result (Program × List Link) := do
  let links ← u.body.imports.mapM (translate units)
  compileUnit (units.map SourceUnit.body) {u.body with imports := links}

def roots (routes : Routes) : List String := (routes.map Prod.snd).eraseDups

def closure (routes : Routes) (units : List SourceUnit) : List String :=
  reachable (units.map SourceUnit.body) units.length (roots routes)

def assemble (routes : Routes) (units : List SourceUnit) : Result Image := do
  if routes.isEmpty then reject "empty-package" "expected at least one public module"
  let api := surface routes units
  for (path,file) in routes do
    if !api.any (·.subpath == path) then reject "empty-boundary" file
  let parts ← units.mapM fun u => atModule u.body.file (compile units u)
  let seen := closure routes units
  for u in units do
    if !seen.contains u.body.file then reject "unused-module" u.body.file
  let p := parts.flatMap Prod.fst
  if (p.map (·.name)).eraseDups.length != p.length then
    reject "duplicate-binding" "ambiguous function identity"
  checkScope p
  let ids := (api.map API.target).eraseDups
  for id in ids do
    if !unrestricted p id then reject "open-precondition" id
  return ⟨routes,units,⟨p,ids,parts.flatMap Prod.snd,none⟩⟩

/-- The two input shapes are disjoint. A triple binds an emitted file
directly. A manifest paired with an inventory binds a package tree. -/
def link (raw : String) : Result Image := do
  let data ← Contract.parseJson raw
  match data with
  | .arr [.str file,.str source,.str spec] =>
    assemble [(".",file)] [← Emitted.artifact file source spec]
  | _ =>
    let (routes,units) ← readWith Emitted.finish raw
    assemble routes units

/-- All raw hypotheses below are checked by kernel reduction on replay.
They expose the invariant separately from the parser's success branch. -/
structure Bound (raw : String) (i : Image) : Prop where
  source : Package.link raw = .ok i
  rootsPresent : i.routes ≠ []
  exports : i.routes.all (fun r =>
    i.api.any (fun a => a.subpath == r.1 && a.file == r.2)) = true
  reached : i.units.all (fun u => (closure i.routes i.units).contains u.body.file) = true
  included : i.units.all (fun u => u.body.declarations.all (fun f =>
    (lookup i.graph.program (qualify u.body.file f.name)).isSome)) = true
  publicNames : i.graph.entryPoints = (i.api.map API.target).eraseDups
  inputs : i.graph.entryPoints.all (unrestricted i.graph.program) = true

def Verified (raw : String) : Prop :=
  ∃ i, Package.Bound raw i ∧ ∀ f ∈ i.graph.program, Valid i.graph.program f

end JsProof.Package
