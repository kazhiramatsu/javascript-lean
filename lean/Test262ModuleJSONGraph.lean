import Test262ModuleJSONRead

/-!
ECMA-262 (2025) §§16.2.1.3 and 16.2.1.8. The Test262 host supplies
distinct normalized names in one directory and one supported attribute
set for JSON. It reuses a module across referrers. Each JSON file is
parsed once, before linking, and contributes exactly one default export.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open GeneratorMeta (V Store)
open Objects

abbrev Cache := List (String × V)

def cached (name : String) : Cache → Option V
  | [] => none
  | (x,v)::tail => if name = x then some v else cached name tail

structure Loaded where
  heap : Store := Data.initial
  cache : Cache := []
  deps : List Program := []
  deriving Repr

def Loaded.add (s : Loaded) (f : Modules.File) : Option Loaded := do
  match ← Modules.fileFormat f.name with
  | .json =>
    let (v,h) ← Data.parse s.heap f.source
    return {s with heap := h, cache := (f.name,v)::s.cache}
  | .javascript =>
    let p ← Read.program .plain f
    guard (p.thenCall.isNone && p.imports.all fun u => decide (u.fromModule.format = .json))
    guard (p.steps.all fun a => match a with | .save .. => true | _ => false)
    return {s with deps := s.deps ++ [p]}

inductive Sources : Loaded → List Modules.File → Loaded → Prop where
  | nil : Sources s [] s
  | cons : s.add file = some next → Sources next files out → Sources s (file::files) out

theorem sources_iff {s out : Loaded} {files : List Modules.File} :
    files.foldlM Loaded.add s = some out ↔ Sources s files out := by
  induction files generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons f fs ih =>
    rw [List.foldlM_cons]
    constructor
    · intro h
      obtain ⟨n,a,b⟩ := Assign.bind_some_iff.mp h
      exact .cons a (ih.mp b)
    · intro h; cases h with
      | cons a b => exact Assign.bind_some_iff.mpr ⟨_,a,ih.mpr b⟩

theorem parsed_json {f : Modules.File} {s t : Loaded}
    (fmt : Modules.fileFormat f.name = some .json) (ok : s.add f = some t) :
    ∃ v, Data.parse s.heap f.source = some (v,t.heap) ∧
      t.cache = (f.name,v)::s.cache ∧ cached f.name t.cache = some v := by
  unfold Loaded.add at ok
  rw [fmt] at ok
  change (Data.parse s.heap f.source >>= _) = _ at ok
  obtain ⟨⟨v,h⟩,parsed,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  refine ⟨v,parsed,rfl,?_⟩
  change cached f.name ((f.name,v)::s.cache) = _
  rw [cached,ite_eq_left rfl]

structure Graph where
  root : Program
  loaded : Loaded
  deriving Repr

def Graph.db (g : Graph) : Modules.Table :=
  ((g.root::g.loaded.deps).map (fun p => (p.file,.valid p.record))) ++
    g.loaded.cache.map (fun data => (data.1,.valid Modules.JSON.synthetic))

def isEffect (u : Use) : Option String :=
  match u.kind with
  | .effect => some u.fromModule.name
  | _ => none

-- The host supplies an unordered set. Visit each JavaScript request at
-- its first occurrence, independent of the host's enumeration order.
def effects (p : Program) := (p.imports.filterMap isEffect).eraseDups

def Loaded.arrange (s : Loaded) (p : Program) : Option Loaded := do
  let names := effects p
  let deps ← names.mapM fun name => s.deps.find? (fun d => d.file == name)
  guard (s.deps.all (fun d => names.contains d.file) && decide (s.deps.length = deps.length))
  return {s with deps}

theorem arranged {s p t} (ok : Loaded.arrange s p = some t) :
    t.heap = s.heap ∧ t.cache = s.cache ∧ t.deps.length = s.deps.length ∧
    s.deps.all (fun d => (effects p).contains d.file) = true ∧
    (effects p).mapM (fun n => s.deps.find? (fun d => d.file == n)) = some t.deps := by
  unfold Loaded.arrange at ok
  obtain ⟨deps,order,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,closed,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  obtain ⟨used,count⟩ := Bool.and_eq_true_iff.mp (acceptedGuard closed)
  exact ⟨rfl,rfl,(of_decide_eq_true count).symm,used,order⟩

-- Source-text dependencies are listed exactly in evaluation order.
-- Their only dependencies are cached JSON modules. Each JSON input
-- must be statically requested before an optional dynamic re-import.
def Graph.closed (g : Graph) : Bool :=
  let uses := (g.root::g.loaded.deps).flatMap Program.imports
  decide (effects g.root = g.loaded.deps.map Program.file) &&
    !g.loaded.cache.isEmpty &&
    g.loaded.cache.all (fun d => uses.any (fun u => u.fromModule.name == d.1)) &&
    g.root.thenCall.all (fun f => (cached f.target g.loaded.cache).isSome)

def read (mode : Mode) (input : List Modules.File) : Option Graph := do
  guard (Modules.distinct (input.map Modules.File.name))
  let f::fs := input | none
  let p ← Read.program mode f
  guard (p.thenCall.isSome == (mode == .asynchronous))
  let raw ← fs.foldlM Loaded.add {}
  let other ← raw.arrange p
  let g := Graph.mk p other
  guard g.closed
  return g

structure Reads (mode : Mode) (files : List Modules.File) (g : Graph) : Prop where
  uniqueNames : Modules.distinct (files.map Modules.File.name) = true
  allFiles : ∃ f fs raw, files = f::fs ∧ Read.program mode f = some g.root ∧
    Sources {} fs raw ∧ raw.arrange g.root = some g.loaded
  callback : g.root.thenCall.isSome = (mode == .asynchronous)
  closed : g.closed = true

theorem read_sound {mode files g} (ok : read mode files = some g) : Reads mode files g := by
  unfold read at ok
  obtain ⟨_,unique,ok⟩ := Assign.bind_some_iff.mp ok
  cases files with
  | nil => contradiction
  | cons f fs =>
    obtain ⟨p,root,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,callback,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨raw,others,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨s,order,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,closed,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨acceptedGuard unique,⟨f,fs,raw,rfl,root,sources_iff.mp others,order⟩,
      eq_of_beq (acceptedGuard callback),acceptedGuard closed⟩

end JsProof.Test262.ModuleJSON
