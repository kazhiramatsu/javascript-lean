import Test262IteratorClosureCalls

/-! Reusable postconditions for eager helpers. A TypeError or a
different constructor never substitutes for an observed thrown
instance of the requested class. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorClosure
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorPlan (Method staticRead static_get)
open IteratorTrace (Memory Cell Response data)
open IteratorInputs (dispatch Dispatched intrinsicAt)
open Iteration.Guard (Context)

structure Test where
  method : Method
  before : Option Bool
  after : Option Bool
  deriving Repr, Lean.ToExpr

def inspect (h : Memory) (i : ObjectId) : Option Bool → Bool
  | none => true
  | some b => decide (readClosed h i = some b)

def Inspected (calls : Calls Cell) (h : Memory) (i : ObjectId) : Option Bool → Prop
  | none => True
  | some b => Get calls h i closedKey (.object i) h.nodes.length (.normal (on b),h)

theorem inspected {h i b} (checked : inspect h i b = true) (calls : Calls Cell) :
    Inspected calls h i b := by
  cases b with
  | none => trivial
  | some _ => exact field_read (of_decide_eq_true checked) calls

def run (c : Context Cell) (q : Test) (h : Memory) (i ctor : ObjectId)
    (arg : V) (seed : Option V) : Option Memory := do
  guard (inspect h i q.before)
  guard (intrinsicAt h i q.method)
  let (.throwValue (.object err),t) ← dispatch c 4 q.method h (.object i) arg seed | none
  guard (!(data t).invalid)
  guard (decide (staticRead t err (key "constructor") = some (.object ctor)))
  guard (inspect t i q.after)
  return t

def Observed (c : Context Cell) (q : Test) (h : Memory) (i ctor : ObjectId)
    (arg : V) (seed : Option V) (t : Memory) :=
  Inspected c.hooks.call h i q.before ∧
  Get c.hooks.call h i (key q.method.label) (.object i) h.nodes.length
    (.normal (.object q.method.id),h) ∧
  ∃ err, Dispatched c 4 q.method h (.object i) arg seed (.throwValue (.object err),t) ∧
    (data t).invalid = false ∧
    Get c.hooks.call t err (key "constructor") (.object err) t.nodes.length
      (.normal (.object ctor),t) ∧ Inspected c.hooks.call t i q.after

theorem observed {c q h i ctor arg seed t}
    (ok : run c q h i ctor arg seed = some t) : Observed c q h i ctor arg seed t := by
  obtain ⟨_,pre,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,target,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨tag,u⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | throwValue v =>
    cases v with
    | object err =>
      obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,kind,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,post,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      have clean := guarded valid
      rw [Bool.not_eq_true'] at clean
      exact ⟨inspected (guarded pre) _,static_get (of_decide_eq_true (guarded target)) _,
        err,IteratorInputs.dispatched called,clean,
        static_get (of_decide_eq_true (guarded kind)) _,inspected (guarded post) _⟩
    | _ => cases rest
  | _ => cases rest

structure Program where
  next : Next
  field : Option Field
  fn : FunctionArg
  test : Test
  expected : String
  deriving Repr, Lean.ToExpr

def execute (p : Program) : Option Memory := do
  let ctor ← IteratorPlan.initial.extra.errors.lookup p.expected
  let (i,h) ← prepare realm p.field
  run (context i p.next p.fn p.field) p.test h i ctor p.fn.value none

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ ctor i h t, IteratorPlan.initial.extra.errors.lookup p.expected = some ctor ∧
    Prepared realm p.field i h ∧
    Observed (context i p.next p.fn p.field) p.test h i ctor p.fn.value none t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases done : execute p with
  | none => rw [done] at ok; cases ok
  | some t =>
    obtain ⟨ctor,expected,rest⟩ := Assign.bind_some_iff.mp done
    obtain ⟨⟨i,h⟩,fresh,ran⟩ := Assign.bind_some_iff.mp rest
    exact ⟨ctor,i,h,t,expected,prepared fresh,observed ran⟩

end JsProof.Test262.IteratorClosure
