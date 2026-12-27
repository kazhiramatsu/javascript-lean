import Test262StringVisitObject

/-! Closed declarations. No method is called during initialization.
The method list can be distributed over a literal and a new child.
Rebinding the constructor prototype is part of the checked history. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringVisit
open Objects
open StringCalls (remember)
open StringScripts (proto World)

structure Layout where
  flags : List String
  baseName : String
  fields : List Field
  child : Option Child
  deriving Lean.ToExpr

def Layout.receiver (l : Layout) :=
  match l.child with
  | none => l.baseName
  | some c => c.localName

def flags : World → List String → World
  | h,[] => h
  | h,name :: names => flags (remember name (.primitive (.flag false)) h) names

def extend (base : ObjectId) (x : Frame) : Option Child → Option (ObjectId × Frame)
  | none => some (base,x)
  | some c => do
    let (i,t) ← construct c base x.heap
    let out ← install .assignment i ⟨t,x.methods⟩ c.own
    return (i,out)

inductive Extended (base : ObjectId) (x : Frame) : Option Child → ObjectId → Frame → Prop where
  | plain : Extended base x none base x
  | derived {c : Child} : Constructed c base x.heap i h →
      Installed .assignment i ⟨h,x.methods⟩ c.own out → Extended base x (some c) i out

theorem extended (ok : extend base x child = some (i,out)) : Extended base x child i out := by
  cases child with
  | none => cases ok; exact .plain
  | some c =>
    obtain ⟨⟨j,t⟩,init,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,put,eq⟩ := Assign.bind_some_iff.mp more
    cases eq
    exact .derived (constructed init) (installed put)

def setup (l : Layout) : Option (ObjectId × Frame) := do
  let h := flags StringScripts.initial l.flags
  let (base,t) := h.allocate (proto 0)
  let x ← install .literal base ⟨t,[]⟩ l.fields
  let named := {x with heap := remember l.baseName (.object base) x.heap}
  extend base named l.child

def Prepared (l : Layout) (i : ObjectId) (out : Frame) :=
  ∃ h base t x, h = flags StringScripts.initial l.flags ∧
    h.allocate (proto 0) = (base,t) ∧ h.node base = none ∧
    Installed .literal base ⟨t,[]⟩ l.fields x ∧
    Extended base {x with heap := remember l.baseName (.object base) x.heap} l.child i out

theorem prepared (ok : setup l = some (i,out)) : Prepared l i out := by
  obtain ⟨x,put,done⟩ := Assign.bind_some_iff.mp ok
  let h := flags StringScripts.initial l.flags
  exact ⟨h,_,_,x,rfl,rfl,h.allocate_fresh (proto 0),installed put,extended done⟩

end JsProof.Test262.StringVisit
