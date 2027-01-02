import PackageBridgeSpec

/-!
One independently emitted ES module replaces a selected package route.
Its declarations come from all the emitted bytes. The function table covers
the entire source graph, even when the selected route is only a subpath.
Public names are compared only on that route, in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Package.Bridge

open PackageRename (Table)

def emitted (source : Image) (file output : String) (names : Table) : Result Image := do
  if !Linked.Reader.fileName file then reject "invalid-module" file
  let (decls, exports) ← Emitted.declarations 0 (bytes output)
  let program ← decls.mapM (attach source file names)
  let unit : SourceUnit := ⟨⟨file, [], program, none⟩, exports⟩
  assemble [(".",file)] [unit]

/-- A public match includes the actual name resolution used by clients.
Aliases of the same declaration are checked separately. -/
private def paired (source bundle : Image) (subpath file : String) (names : Table)
    (a b : API) : Bool :=
  decide (a.subpath = subpath ∧ b.subpath = "." ∧ b.file = file ∧ a.name = b.name ∧
    names.lookup a.target = some b.target ∧
    dispatch source subpath a.name = some a.target ∧
    dispatch bundle "." b.name = some b.target)

def coversSource (source bundle : Image) (subpath file : String) (names : Table) : Bool :=
  source.api.all fun a =>
    if a.subpath = subpath then bundle.api.any (paired source bundle subpath file names a)
    else true

def coversBundle (source bundle : Image) (subpath file : String) (names : Table) : Bool :=
  bundle.api.all fun b => source.api.any (fun a => paired source bundle subpath file names a b)

def compare (source : Image) (subpath file output : String) (names : Table) : Result Image :=
  match emitted source file output names with
  | .error d => .error d
  | .ok bundle =>
    if PackageRename.check names source.graph.program bundle.graph.program = true then
      if contracts names source.graph.program bundle.graph.program = true then
        if bundle.api.isEmpty = false then
          if coversSource source bundle subpath file names = true then
            if coversBundle source bundle subpath file names = true then .ok bundle
            else reject "unexpected-export" "bundle exposes a different name or target"
          else reject "missing-export" "bundle misses a source name or target"
        else reject "empty-boundary" file
      else reject "contract-mismatch" "linked contracts differ"
    else reject "program-mismatch" "expected a complete renaming of the source graph"

structure Bound (source : Image) (subpath file output : String) (names : Table)
    (bundle : Image) : Prop where
  comparison : compare source subpath file output names = .ok bundle
  compiled : emitted source file output names = .ok bundle
  checked : PackageRename.check names source.graph.program bundle.graph.program = true
  specs : contracts names source.graph.program bundle.graph.program = true
  present : bundle.api.isEmpty = false
  forward : coversSource source bundle subpath file names = true
  backward : coversBundle source bundle subpath file names = true

variable {source bundle : Image} {subpath file output : String} {names : Table}

theorem bound (ok : compare source subpath file output names = .ok bundle) :
    Bound source subpath file output names bundle := by
  have eq := ok
  unfold compare at eq
  split at eq
  · cases eq
  · repeat' first | split at eq | contradiction
    cases eq
    exact ⟨ok,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩

structure Match (source bundle : Image) (subpath file : String) (names : Table) (a b : API) :
    Prop where
  original : a ∈ source.api
  bundled : b ∈ bundle.api
  path : a.subpath = subpath
  root : b.subpath = "."
  basename : b.file = file
  publicName : a.name = b.name
  row : names.lookup a.target = some b.target
  fromSource : dispatch source subpath a.name = some a.target
  fromBundle : dispatch bundle "." b.name = some b.target

private theorem matched {a b : API} (left : a ∈ source.api) (right : b ∈ bundle.api)
    (ok : paired source bundle subpath file names a b = true) :
    Match source bundle subpath file names a b := by
  unfold paired at ok
  obtain ⟨path, root, basename, publicName, row, fromSource, fromBundle⟩ := of_decide_eq_true ok
  exact ⟨left, right, path, root, basename, publicName, row, fromSource, fromBundle⟩

theorem Bound.toSource (bind : Bound source subpath file output names bundle)
    {b : API} (right : b ∈ bundle.api) :
    ∃ a, Match source bundle subpath file names a b := by
  obtain ⟨a, left, ok⟩ := Rows.witness (Rows.every bind.backward b right)
  exact ⟨a, matched left right ok⟩

theorem Bound.toBundle (bind : Bound source subpath file output names bundle)
    {a : API} (left : a ∈ source.api) (path : a.subpath = subpath) :
    ∃ b, Match source bundle subpath file names a b := by
  have needed := Rows.every bind.forward a left
  rw [ite_eq_left path] at needed
  obtain ⟨b, right, ok⟩ := Rows.witness needed
  exact ⟨b, matched left right ok⟩

theorem Bound.nonempty (bind : Bound source subpath file output names bundle) :
    ∃ a b, Match source bundle subpath file names a b := by
  have has := bind.present
  cases entries : bundle.api with
  | nil => rw [entries] at has; contradiction
  | cons b bs =>
    obtain ⟨a, eq⟩ := bind.toSource (b:=b) (by rw [entries]; exact .head _)
    exact ⟨a,b,eq⟩

end JsProof.Package.Bridge
