import Test262PrimitiveSurface

/-! Object.getPrototypeOf paths and the right-hand side of the
pointer comparison refer to the very same intrinsic projection. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveSurface
open Objects
open PrimitiveHome (key)

structure Path where
  owner : Entry
  instanceSide : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def Path.valid (p : Path) := !p.instanceSide || !p.owner.singleton

def Path.id (p : Path) := if p.instanceSide then p.owner.proto else p.owner.id

def Path.node (p : Path) := if p.instanceSide then PrimitiveSurface.instanceSide p.owner
  else root p.owner

def Path.heap (p : Path) := realm p.owner

structure Bound (p : Path) : Prop where
  registered : entry p.owner.name = some p.owner
  root : Reads p.heap 0 (key p.owner.name) (.object p.owner.id)
  member : p.instanceSide = true → Reads p.heap p.owner.id (key "prototype") (.object p.id)
  node : p.heap.node p.id = some p.node

theorem bound {p : Path} (valid : p.valid = true) : Bound p := by
  refine ⟨indexed _,binding _,?_,?_⟩
  · intro yes
    rw [Path.id,ite_eq_left yes]
    rw [Path.valid,yes] at valid
    apply instance_link
    cases eq : p.owner.singleton with
    | false => rfl
    | true => rw [eq] at valid;cases valid
  · rw [Path.id,Path.node]
    split
    · exact proto_node _
    · exact root_node _

inductive Parent where
  | null | function | object | error | errorPrototype
  deriving Repr, Lean.ToExpr

def Parent.expected : Parent → Objects.Value
  | .null => .primitive .null
  | .function => .object 4
  | .object => .object 3
  | .error => .object 11
  | .errorPrototype => .object 12

def Parent.Resolved (h : Heap Unit) : Parent → Prop
  | .null => True
  | .function => Reads h 0 (key "Function") (.object 10) ∧
      Reads h 10 (key "prototype") (.object 4)
  | .object => Reads h 0 (key "Object") (.object 1) ∧ Reads h 1 (key "prototype") (.object 3)
  | .error => Reads h 0 (key "Error") (.object 11)
  | .errorPrototype => Reads h 0 (key "Error") (.object 11) ∧
      Reads h 11 (key "prototype") (.object 12)

theorem globals (x : Entry) :
    Reads (realm x) 0 (key "Function") (.object 10) ∧
    Reads (realm x) 0 (key "Object") (.object 1) ∧
    Reads (realm x) 0 (key "Error") (.object 11) := by
  refine ⟨reads (o:=global x) (w:=true) (e:=false) (c:=true) rfl ?_,
    reads (o:=global x) (w:=true) (e:=false) (c:=true) rfl ?_,
    reads (o:=global x) (w:=true) (e:=false) (c:=true) rfl ?_⟩
  all_goals cases x <;> rfl

theorem resolved (x : Entry) (rhs : Parent) : rhs.Resolved (realm x) := by
  obtain ⟨fn,obj,err⟩ := globals x
  cases rhs with
  | null => trivial
  | function => exact ⟨fn,reads (o:=ctor 4 4) (w:=false) (e:=false) (c:=false) rfl rfl⟩
  | object => exact ⟨obj,reads (o:=PrimitiveHome.contents .current .object)
      (w:=false) (e:=false) (c:=false) rfl rfl⟩
  | error => exact err
  | errorPrototype => exact ⟨err,reads (o:=ctor 4 12) (w:=false) (e:=false) (c:=false) rfl rfl⟩

structure Query where
  path : Path
  rhs : Parent
  deriving Repr, Lean.ToExpr

def Query.check (q : Query) := q.path.valid &&
  Properties.same (Prototypes.encode q.path.node.prototype) q.rhs.expected

structure Observed (q : Query) : Prop where
  source : Bound q.path
  answer : q.rhs.Resolved q.path.heap
  obtained : ∃ o, q.path.heap.node q.path.id = some o ∧
    Prototypes.encode o.prototype = q.rhs.expected

theorem observed {q : Query} (ok : q.check = true) : Observed q := by
  rw [Query.check,Bool.and_eq_true,Properties.same_iff] at ok
  have found := bound ok.1
  exact ⟨found,resolved _ _,_,found.node,ok.2⟩

theorem Observed.direct {q : Query} (done : Observed q) :
    (q.path.heap.node q.path.id).map (fun o => Prototypes.encode o.prototype) =
      some q.rhs.expected := by
  obtain ⟨_,read,identity⟩ := done.obtained
  rw [read,Option.map_some,identity]

end JsProof.Test262.PrimitiveSurface
