import Test262ModuleImportSpaceRead

/-!
Prefix declarations, the parameter and continuation locals must be
disjoint. The only supported free names are those from the fixed realm
and the exact forwarding helper. There are no writes from dependencies
into the caller or other modules.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open ModuleNamespace ModuleLive
namespace Read

def binding : Action → Option String
  | .save true x _ | .collection x _ | .core (.declaration x _) => some x
  | _ => none

def locals (p : Program) := (p.pre ++ p.body).filterMap binding

def bound (p : Program) : List String :=
  match p.frame with
  | .handler => p.param :: locals p
  | .awaiting x => x :: p.param :: locals p

def temporary : Action → Bool
  | .core (.declaration _ (.variable none)) | .observe _ | .perform _ | .forKeys .. => true
  | .save true _ .symbol | .save _ _ (.apply .descriptor _ _) | .save _ _ .object | .save _ _ (.list ..) => true
  | _ => false

-- Folding two disjoint layers of locals together is safe here.
-- The prefix only allocates literals. Its bindings are read-only to
-- the continuation, which writes its own temporaries exclusively.
def isolated (p : Program) : Bool :=
  Modules.distinct (bound p) && (bound p).all Realm.available &&
  p.body.all temporary && p.body.all (fun a => match a with
    | .save false x _ => (p.body.filterMap binding).contains x
    | _ => true)

-- Keep the dependency graph closed and free of observer calls.
-- Namespace property effects, when present, belong to the caller only.
def passive (u : ModuleNamespace.Unit) : Bool :=
  u.code.all (fun a => match a with
    | .core (.declaration ..) | .core (.request ..) | .core (.publish ..)
    | .core (.forward ..) | .core (.star _) | .core .empty => true
    | _ => false)

def resolve (goal : Goal) (root : Modules.File) (p : Program)
    (deps : List Modules.File) : Option Request := do
  guard (isolated p)
  guard (Modules.distinct (root.name :: deps.map Modules.File.name))
  let children ← ModuleNamespace.Parse.graph deps
  guard (children.all passive)
  return ⟨goal,root.name,p,children⟩

def graph (goal : Goal) : List Modules.File → Option Request
  | [] => none
  | root :: deps => do
    guard (decide (Modules.fileFormat root.name = some .javascript))
    let ts ← Scan.tokenize goal root.source
    let p ← program ts
    resolve goal root p deps
end Read

end JsProof.Test262.ModuleImportSpace
