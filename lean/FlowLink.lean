import FlowFiles
import FlowWorld

/-!
Linking uses two passes. The first reserves all function identities. The
second installs the lexical bindings visible at each declaration. Both
own and imported names must point to the intended declaration in the
final program, and an imported target must be exported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Graph

abbrev Units := List UnitSource

structure Edge where
  binding : String
  target : String
  imported : Bool
  deriving Repr, Lean.ToExpr

def qualified (path name : String) := path ++ ":" ++ name

def targets (u : UnitSource) : List Edge :=
  u.imports.map (fun a => ⟨a.binding,qualified a.target a.exported,true⟩) ++
  u.functions.map (fun d => ⟨d.name,qualified u.name d.name,false⟩)

def reserve (us : Units) : Module :=
  us.flatMap fun u => u.functions.map fun d => {d with name := qualified u.name d.name}

def slot (us : Units) (e : Edge) : Nat :=
  (Module.resolve (reserve us) e.target).getD 0

abbrev Bindings := List (String × Nat)

def bindings (us : Units) (u : UnitSource) (params : List String) : Bindings :=
  ((targets u).filter (fun e => !params.contains e.binding)).map fun e =>
    (e.binding,slot us e)

/-- A fresh parameter frame receives the immutable module bindings.
Parameters shadow those bindings. Block locals and catch parameters
use the ordinary scope rules. The preceding source check enforces the
temporal dead zone also for locals shadowing imports. -/
def install : Bindings → List Stmt
  | [] => []
  | (x,i) :: rest => .declare false x (.lit (.object i)) :: install rest

def compile (us : Units) (u : UnitSource) (d : Decl) : Decl :=
  {d with
    name := qualified u.name d.name
    body := install (bindings us u d.params) ++ d.body}

def program (us : Units) : Module := us.flatMap fun u => u.functions.map (compile us u)

/-- Check the assigned slot against the final declaration and export.
An invalid first-pass address is zero, which never denotes a function. -/
def valid (us : Units) (m : Module) (e : Edge) : Bool :=
  let id := slot us e
  match Module.functionAt m id with
  | none => false
  | some d => decide (Module.resolve m e.target = some id) && decide (d.name = e.target) &&
      (!e.imported || d.exported)

def absent (x : String) : List String → Bool
  | [] => true
  | y :: ys => decide (x ≠ y) && absent x ys

def unique : List String → Bool
  | [] => true
  | x :: rest => absent x rest && unique rest

structure Image where
  units : Units
  code : Module
  deriving Repr, Lean.ToExpr

def assemble (us : Units) : Result Image :=
  if !unique (us.map UnitSource.name) then reject "flow-duplicate" "duplicate module name"
  else
    let m := program us
    if us.all (fun u => (targets u).all (valid us m)) then .ok ⟨us,m⟩
    else reject "flow-link" "a module or a named function export is missing"

def link (files : List File) : Result Image := do
  let us ← readAll files
  assemble us

/-- The selected identity has a matching function and the declaring module
makes it visible. A lookup by its fully qualified name finds the same slot. -/
def Resolved (us : Units) (m : Module) (e : Edge) : Prop :=
  Module.resolve m e.target = some (slot us e) ∧
  ∃ d, Module.functionAt m (slot us e) = some d ∧ d.name = e.target ∧
    (e.imported = true → d.exported = true)

theorem valid_exact {us m e} : valid us m e = true ↔ Resolved us m e := by
  unfold valid Resolved
  cases h : Module.functionAt m (slot us e) with
  | none =>
    simp only [h]
    constructor
    · intro contra; cases contra
    · rintro ⟨_,d,contra,_⟩; cases contra
  | some d =>
    simp only [h,Bool.and_eq_true,decide_eq_true_iff]
    constructor
    · rintro ⟨⟨hit,name⟩,opened⟩
      refine ⟨hit,d,rfl,name,?_⟩
      intro required
      rw [required] at opened
      exact opened
    · rintro ⟨hit,d',same,name,ok⟩
      cases same
      refine ⟨⟨hit,name⟩,?_⟩
      cases imported : e.imported with
      | false => rfl
      | true => exact ok imported

theorem absent_exact {x : String} {xs : List String} : absent x xs = true ↔ x ∉ xs := by
  induction xs with
  | nil => exact ⟨fun _ h => (by cases h),fun _ => rfl⟩
  | cons y ys ih =>
    rw [absent,Bool.and_eq_true,decide_eq_true_iff,ih,List.mem_cons,not_or]

theorem unique_exact {xs : List String} : unique xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih =>
    rw [unique,Bool.and_eq_true,absent_exact,ih,List.nodup_cons]

private theorem every {α : Type} {p : α → Bool} {xs : List α} :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨first,rest⟩ y hit
      cases hit with
      | head => exact first
      | tail _ mem => exact rest _ mem
    · intro h
      exact ⟨h _ (.head _),fun y mem => h y (.tail _ mem)⟩

structure Linked (files : List File) (image : Image) : Prop where
  parsed : Parsed files image.units
  filesDistinct : (image.units.map UnitSource.name).Nodup
  code : image.code = program image.units
  resolved : ∀ u ∈ image.units, ∀ e ∈ targets u, Resolved image.units image.code e

theorem link_exact {files img} : link files = .ok img ↔ Linked files img := by
  constructor
  · intro h
    unfold link at h
    cases read : readAll files with
    | error d => rw [read] at h; cases h
    | ok units =>
      rw [read] at h
      change assemble units = .ok img at h
      unfold assemble at h
      split at h
      · cases h
      · rename_i nodup
        simp at nodup
        dsimp only at h
        split at h
        · rename_i all
          cases h
          refine ⟨read_exact.mp read,unique_exact.mp nodup,rfl,?_⟩
          intro u used e found
          exact valid_exact.mp (every.mp (every.mp all u used) e found)
        · cases h
  · intro h
    have all : img.units.all (fun u => (targets u).all (valid img.units img.code)) = true :=
      every.mpr fun u used => every.mpr fun e found =>
        valid_exact.mpr (h.resolved u used e found)
    rw [h.code] at all
    unfold link
    rw [read_exact.mpr h.parsed]
    change assemble img.units = .ok img
    simp only [assemble, unique_exact.mpr h.filesDistinct, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, all]
    rw [← h.code]

end JsProof.Flow.Graph
