import Test262StringRawTagFrame

/-! A single Script in a fresh realm. Each assertion contains its own
parse site, evaluated once. Template allocation extends the ordinary
String realm without mutating its bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.StringRawTag
open Objects
open Values (Text)
open TemplateValues (Literal)
open TemplateValues

structure Example where
  literal : Literal Objects.Value
  expected : Text
  deriving Lean.ToExpr, Repr

abbrev Program := List Example

def start : Template.State := {heap := ⟨StringRaw.initial.nodes,()⟩}

def binding (i : ObjectId) : Objects.Object := (start.heap.node i).getD {}

def site (n : Nat) : Template.Site := ⟨0,0,n⟩

structure Ready (w : Template.State) (next : Nat) : Prop where
  valid : w.Valid
  global : w.heap.node 34 = some (binding 34)
  ctor : w.heap.node 35 = some (binding 35)
  raw : w.heap.node 40 = some (binding 40)
  fresh : ∀ n, next ≤ n → Template.find (site n) w.cache = none

theorem ready : Ready start 0 :=
  ⟨(fun _ _ h => nomatch h),rfl,rfl,rfl,fun _ _ => rfl⟩

variable {w u : Template.State} {n : Nat}

def Selected (w : Template.State) :=
  Properties.Method.mk ["String"] "raw" "raw" 1 ∈ Properties.standard "String" ∧
    Get inaccessible w.heap 34 (PrimitiveHome.key "String") (.object 34) 1
      (.normal (.object 35),w.heap) ∧
    Get inaccessible w.heap 35 Objects.StringRaw.rawKey (.object 35) 1
      (.normal (.object 40),w.heap) ∧ w.heap.node 40 = some (binding 40)

theorem Ready.selected (ok : Ready w n) : Selected w :=
  ⟨StringPosition.listed 2 rfl,
   ⟨_,.own ok.global (show (binding 34).own (PrimitiveHome.key "String") =
      some (.data (.object 35) true false true) from rfl),.data⟩,
   ⟨_,.own ok.ctor (show (binding 35).own Objects.StringRaw.rawKey =
      some (.data (.object 40) true false true) from rfl),.data⟩,ok.raw⟩

theorem Ready.next (ok : Ready w n) (step : Template.Request w (site n) 1 xs i u) :
    Ready u (n+1) := by
  refine ⟨step.valid ok.valid,step.preserves ok.global,step.preserves ok.ctor,
    step.preserves ok.raw,?_⟩
  intro j later
  have other : site j ≠ site n := by
    intro eq
    have h : j = n := congrArg Template.Site.offset eq
    subst j
    exact Nat.not_succ_le_self n later
  rw [step.others other]
  exact ok.fresh j (Nat.le_trans (Nat.le_succ n) later)

structure Captured (w : Template.State) (n : Nat) (l : Literal Objects.Value)
    (i : ObjectId) (u : Template.State) : Prop where
  requested : Template.Request w (site n) 1 l.parts i u
  distinct : w.heap.node i = none ∧ w.heap.node (i+1) = none
  live : Template.Live u.heap 1 i l.parts
  stable : Template.request u (site n) 1 l.parts = some (i,u)
  frozen : Integrity.Holds .frozen (Template.cooked 1 l.parts (i+1)) ∧
    Integrity.Holds .frozen (Template.raw 1 l.parts)
  width : l.parts.length = l.arguments.length+1

theorem captured (ok : Ready w n) {l : Literal Objects.Value}
    (step : Template.Request w (site n) 1 l.parts i u) : Captured w n l i u :=
  ⟨step,step.fresh_id (ok.fresh n (Nat.le_refl _)),step.live ok.valid,
    step.repeat ok.valid,Template.frozen ..,l.size⟩

end JsProof.Test262.StringRawTag
