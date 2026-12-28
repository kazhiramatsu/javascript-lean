import Test262TemplateStepsDivide

/-!
Every result must be stored in its own global slot before SameValue.
For pairs, evaluate the array, read both elements via Get and perform
Number addition. SameValue includes NaN and signed-zero behavior.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateSteps
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open TemplateExpressions
open Compound.ArithmeticNumber (sum quotient)
open ArrowBindings (Store)

namespace Division
open Objects.Assign (indexKey)

structure Probe where
  name : String
  left : Term
  right : Option Term
  expected : V
  deriving Repr, Lean.ToExpr

def install (h : Store) (p : Probe) : Option Store := do
  let x ← term p.left
  match p.right with
  | none => write h p.name x
  | some other => do
    let y ← term other
    let (i,u) ← ArrowBindings.array h [x,y]
    write u p.name (.object i)

def project (h : Store) (p : Probe) : Option V := do
  let v ← TemplateSteps.read h p.name
  match p.right with
  | none => pure v
  | some _ => do
    let x ← ArrowBindings.property h v (indexKey 0)
    let y ← ArrowBindings.property h v (indexKey 1)
    ArrowBindings.arithmetic false x y

def step (h : Store) (p : Probe) : Option Store := do
  let t ← install h p
  let actual ← project t p
  guard (Test262.Properties.same actual p.expected)
  pure t

def ReadAt (h : Store) (i n : ObjectId) (v : V) :=
  Get FunctionNew.deny h i (indexKey n) (.object i) h.nodes.length (.normal v,h)

theorem element_iff : ArrowBindings.property h (.object i) (indexKey n) = some v ↔
    ReadAt h i n v :=
  ⟨ArrowBindings.property_observed,fun got => ArrowBindings.property_iff.mpr ⟨_,got⟩⟩

inductive Compared (p : Probe) (h t : Store) : Prop where
  | scalar : p.right = none → Divided p.left p.expected → write h p.name p.expected = some t →
      Compared p h t
  | pair : p.right = some q → Divided p.left x → Divided q y →
      ArrowBindings.ArrayResult h [x,y] i u → write u p.name (.object i) = some t →
      ReadAt t i 0 a → ReadAt t i 1 b → ArrowBindings.arithmetic false a b = some p.expected →
      Compared p h t

theorem step_iff : step h p = some t ↔ Compared p h t := by
  constructor
  · intro ok
    obtain ⟨_,init,ok⟩ := unpack ok
    obtain ⟨v,got,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    rw [(Test262.Properties.same_iff ..).mp (allowed same)] at got
    obtain ⟨x,first,init⟩ := unpack init
    cases right : p.right with
    | none =>
      rw [right] at init
      rw [project,(readback init).1] at got
      dsimp only [Bind.bind,Option.bind] at got
      rw [right] at got
      cases got
      exact .scalar right (term_iff.mp first) init
    | some q =>
      rw [right] at init
      obtain ⟨y,second,init⟩ := unpack init
      obtain ⟨⟨i,u⟩,arr,put⟩ := unpack init
      rw [project,(readback put).1] at got
      dsimp only [Bind.bind,Option.bind] at got
      rw [right] at got
      obtain ⟨_,a,rest⟩ := unpack got
      obtain ⟨_,b,add⟩ := unpack rest
      exact .pair right (term_iff.mp first) (term_iff.mp second)
        (ArrowBindings.array_iff.mp arr) put (element_iff.mp a) (element_iff.mp b) add
  · intro compared
    have both : install h p = some t ∧ project t p = some p.expected := by
      cases compared with
      | scalar right x put =>
        constructor
        · rw [install,term_iff.mpr x]
          dsimp only [Bind.bind,Option.bind]
          rw [right]; exact put
        · rw [project,(readback put).1]
          dsimp only [Bind.bind,Option.bind]
          rw [right]; rfl
      | pair right x y arr put a b add =>
        constructor
        · rw [install,term_iff.mpr x]
          dsimp only [Bind.bind,Option.bind]
          rw [right]
          exact repack (term_iff.mpr y) (repack (ArrowBindings.array_iff.mpr arr) put)
        · rw [project,(readback put).1]
          dsimp only [Bind.bind,Option.bind]
          rw [right]
          exact repack (element_iff.mpr a) (repack (element_iff.mpr b) add)
    exact repack both.1 (repack both.2
      (repack (permit ((Test262.Properties.same_iff ..).mpr rfl)) rfl))

def run (h : Store) : List Probe → Option Store
  | [] => some h
  | p::ps => do run (← step h p) ps

inductive ComparedAll : List Probe → Store → Store → Prop where
  | nil : ComparedAll [] h h
  | cons : Compared p h t → ComparedAll ps t u → ComparedAll (p::ps) h u

theorem run_iff : run h ps = some u ↔ ComparedAll ps h u := by
  constructor
  · intro ok
    induction ps generalizing h with
    | nil => cases ok; exact .nil
    | cons p ps ih =>
      obtain ⟨_,hit,rest⟩ := unpack ok
      exact .cons (step_iff.mp hit) (ih rest)
  · intro steps
    induction steps with
    | nil => rfl
    | cons hit _ ih => exact repack (step_iff.mpr hit) ih

def initial (ps : List Probe) := beginScript (ps.map Probe.name)

def check (ps : List Probe) := !ps.isEmpty && (run (initial ps) ps).isSome

def Effects (ps : List Probe) := ps ≠ [] ∧ ∃ t, ComparedAll ps (initial ps) t

theorem check_iff (ps : List Probe) : check ps = true ↔ Effects ps := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨nonempty,done⟩
    refine ⟨fun bad => ?_,?_⟩
    · rw [bad] at nonempty; cases nonempty
    · cases hit : run (initial ps) ps with
      | none => rw [hit] at done; cases done
      | some t => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨nonempty,t,ok⟩
    refine ⟨?_,?_⟩
    · cases eq : ps with
      | nil => exact False.elim (nonempty eq)
      | cons => rfl
    · rw [run_iff.mpr ok]; rfl

end Division

end JsProof.Test262.TemplateSteps
