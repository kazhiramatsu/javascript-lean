import Test262IteratorProposalSurface

/-! EvaluateNew evaluates the property reference and actual arguments
before checking [[Construct]]. A class expression inherits its parent's
static properties. Its own prototype is not the constructor's parent. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalConstruct
open Objects
open GeneratorMeta (key V guarded)
open IteratorProposal (Method)
open IteratorProposalSurface (resolve resolved)
open IteratorPlan (iterProto iterCtor staticRead static_get)
open IteratorMapped (Read)
open IteratorSurface (inert globalId)
open IteratorTrace (Memory)
open Constructors (Argument Arguments evaluate evaluate_steps)

inductive Site where
  | iterator | prototype | subclass
  deriving Repr, Lean.ToExpr

structure Attempt where
  site : Site
  method : Method
  args : List Argument
  typeError : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  body : Option Nat
  attempts : List Attempt
  deriving Repr, Lean.ToExpr

def realm (installed : Bool) := if installed then IteratorProposal.initial else IteratorProposal.base

def target (it : ObjectId) (h : Memory) : Site → Option (ObjectId × Memory)
  | .iterator => some (it,h)
  | .prototype => do
    guard (decide (staticRead h globalId (key "Iterator") = some (.object iterCtor)))
    guard (decide (staticRead h iterCtor (key "prototype") = some (.object iterProto)))
    return (iterProto,h)
  | .subclass => do
    guard (decide (staticRead h globalId (key "Iterator") = some (.object iterCtor)))
    IteratorShape.derive h

inductive Target (it : ObjectId) (h : Memory) : Site → ObjectId → Memory → Prop where
  | iterator : Target it h .iterator it h
  | prototype : Read h globalId (key "Iterator") (.object iterCtor) →
      Read h iterCtor (key "prototype") (.object iterProto) → Target it h .prototype iterProto h
  | subclass : Read h globalId (key "Iterator") (.object iterCtor) →
      IteratorShape.Derived h c t → Target it h .subclass c t

theorem selected {it h s i t} (ok : target it h s = some (i,t)) : Target it h s i t := by
  cases s with
  | iterator => cases ok; exact .iterator
  | prototype =>
    obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,proto,rest⟩ := Assign.bind_some_iff.mp rest
    cases rest
    exact .prototype (static_get (of_decide_eq_true (guarded ctor)))
      (static_get (of_decide_eq_true (guarded proto)))
  | subclass =>
    obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp ok
    exact .subclass (static_get (of_decide_eq_true (guarded ctor)))
      (IteratorShape.derived_iff.mp rest)

-- Even in the proposal realm, the derived class has no static method.
def inherited (installed : Bool) : Site → Bool
  | .subclass => false
  | _ => installed

def expected (a : Attempt) (installed : Bool) : V :=
  if inherited installed a.site then .object a.method.id else .primitive .undef

def attempt (it : ObjectId) (installed : Bool) (h : Memory) (a : Attempt) : Option Memory := do
  let (i,t) ← target it h a.site
  let (.normal actual,u) ← get inert t i (key a.method.name) (.object i) t.nodes.length | none
  guard (decide (actual = expected a installed))
  guard a.typeError
  return u

inductive Rejected (m : Method) : V → Objects.Completion Unit → Prop where
  | absent : Rejected m (.primitive .undef) .typeError
  | method : resolve m.id = some (.method m.entry) →
      ¬ Constructors.Constructible (.method m.entry) →
      Rejected m (.object m.id) .typeError

def Caught (it : ObjectId) (installed : Bool) (h : Memory) (a : Attempt) (u : Memory) :=
  ∃ i t, Target it h a.site i t ∧
    Get inert t i (key a.method.name) (.object i) t.nodes.length
      (.normal (expected a installed),u) ∧
    Arguments u.nodes.length a.args (evaluate u.nodes.length a.args).1 (evaluate u.nodes.length a.args).2 ∧
    Rejected a.method (expected a installed) .typeError ∧ a.typeError = true

theorem caught {it installed h a u}
    (ok : attempt it installed h a = some u) : Caught it installed h a u := by
  unfold attempt at ok
  obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨result,z⟩,read,rest⟩ := Assign.bind_some_iff.mp rest
  cases result with
  | normal actual =>
    obtain ⟨_,eq,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,err,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have same : actual = expected a installed := of_decide_eq_true (guarded eq)
    rw [same] at read
    refine ⟨i,t,selected made,get_iff.mpr read,evaluate_steps _ _,?_,guarded err⟩
    unfold expected
    split
    · exact .method (resolved a.method).2.1 (resolved a.method).2.2
    · exact .absent
  | _ => cases rest

def run (it : ObjectId) (installed : Bool) : Memory → List Attempt → Option Memory
  | h,[] => some h
  | h,a::xs => (attempt it installed h a).bind fun u => run it installed u xs

inductive Catches (it : ObjectId) (installed : Bool) : Memory → List Attempt → Memory → Prop where
  | nil : Catches it installed h [] h
  | cons : Caught it installed h a u → Catches it installed u rest t →
      Catches it installed h (a::rest) t

theorem catches {it installed h xs t}
    (ok : run it installed h xs = some t) : Catches it installed h xs t := by
  induction xs generalizing h with
  | nil => cases ok; exact .nil
  | cons a rest ih =>
    obtain ⟨_,one,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (caught one) (ih tail)

-- Creating the generator leaves its body suspended. Neither the new
-- expressions nor the class heritage operation call its next method.
def execute (installed : Bool) (p : Program) : Option Memory := do
  let (it,h) ← IteratorCrossBrand.generate (realm installed)
  run it installed h p.attempts

def check (p : Program) := (execute true p).isSome && (execute false p).isSome

def Verified (p : Program) := ∀ installed, ∃ it h t,
  IteratorCrossBrand.Generated (realm installed) it h ∧ Catches it installed h p.attempts t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  intro installed
  have both := Bool.and_eq_true_iff.mp ok
  have yes : (execute installed p).isSome = true := by
    cases installed with
    | true => exact both.1
    | false => exact both.2
  cases done : execute installed p with
  | none => rw [done] at yes; cases yes
  | some t =>
    unfold execute at done
    obtain ⟨⟨it,h⟩,made,rest⟩ := Assign.bind_some_iff.mp done
    exact ⟨it,h,t,IteratorCrossBrand.generated made,catches rest⟩

end JsProof.Test262.IteratorProposalConstruct
