import Test262TemplateValuesLiteral

/-!
The supplied calls use distinct source nodes. Each argument can be
observed only via the current template's own frozen slots, its raw array,
or the first evaluated substitution. Preserve the registry between calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

open Template (State Site Live Request atIndex base find request request_iff)
open Objects (Calls Get)

inductive Access (h : Heap Unit) (i : ObjectId) (l : Literal V) : Field → V → Prop where
  | cooked : atIndex l.parts j = some s →
      (∀ call, Get call h i (indexKey j) (.object i) 1 (.normal s.value,h)) →
      Access h i l (.cooked j) s.value
  | raw : atIndex l.parts j = some s →
      (∀ call, Get call h i (key "raw") (.object i) 1 (.normal (.object (i+1)),h)) →
      (∀ call, Get call h (i+1) (indexKey j) (.object (i+1)) 1 (.normal s.spelling,h)) →
      Access h i l (.raw j) s.spelling
  | argument : l.arguments.head? = some v → Access h i l .argument v

theorem Access.project {h i l f v} (read : Access h i l f v) : f.eval l = some v := by
  cases read with
  | cooked found _ => rw [Field.eval,found]; rfl
  | raw found _ _ => rw [Field.eval,found]; rfl
  | argument got => exact got

theorem access_iff {h i l f v} (live : Live h base i (Literal.parts l))
    (bound : l.parts.length ≤ Objects.Arrays.maxLength) :
    Field.eval l f = some v ↔ Access h i l f v := by
  refine ⟨?_,Access.project⟩
  intro ok
  cases f with
  | argument => exact .argument ok
  | cooked j =>
    cases found : atIndex l.parts j with
    | none => rw [Field.eval,found] at ok; cases ok
    | some s =>
      rw [Field.eval,found] at ok; cases ok
      exact .cooked found (fun call => (live.get bound found call).1)
  | raw j =>
    cases found : atIndex l.parts j with
    | none => rw [Field.eval,found] at ok; cases ok
    | some s =>
      rw [Field.eval,found] at ok; cases ok
      exact .raw found (fun call => (live.get bound found call).2.1)
        (fun call => (live.get bound found call).2.2)

def site (n : Nat) : Site := ⟨0,0,n⟩

def Ready (s : State) (n : Nat) :=
  s.Valid ∧ ∀ m, n ≤ m → find (site m) s.cache = none

theorem ready : Ready Template.start 0 := ⟨Template.initial,fun _ _ => rfl⟩

theorem progress {w i n xs u} (init : Ready w n) (step : Request w (site n) base xs i u) :
    Ready u (n+1) ∧ w.heap.node i = none ∧ w.heap.node (i+1) = none := by
  refine ⟨⟨step.valid init.1,?_⟩,step.fresh_id (init.2 n (Nat.le_refl _))⟩
  intro m larger
  have ne : site m ≠ site n := fun eq => Nat.ne_of_gt larger (congrArg Site.offset eq)
  rw [step.others ne]
  exact init.2 m (Nat.le_of_lt larger)

structure Invoked (w : State) (n : Nat) (tag : Tag) (i : ObjectId) (u : State) : Prop where
  issued : Request w (site n) base tag.literal.parts i u
  fresh : w.heap.node i = none ∧ w.heap.node (i+1) = none
  live : Live u.heap base i tag.literal.parts
  compared : ∀ q ∈ tag.tests, Access u.heap i tag.literal q.field q.expected

theorem invoke_iff {w n tag} (start : Ready w n) :
    Tag.check tag = true ↔ ∃ i u, Invoked w n tag i u := by
  rw [Tag.check_iff]
  constructor
  · rintro ⟨bound,verified⟩
    have seen := start.2 n (Nat.le_refl _)
    cases create : Template.allocate base tag.literal.parts w.heap with
    | mk i t =>
      let u : State := ⟨t,⟨site n,base,tag.literal.parts,i⟩::w.cache⟩
      have step : Request w (site n) base tag.literal.parts i u :=
        .fresh (by intro empty; cases empty) bound seen create
      have live := step.live start.1
      exact ⟨i,u,step,(progress start step).2,live,
        fun q mem => (access_iff live bound).mp (verified q mem)⟩
  · rintro ⟨i,u,done⟩
    have size : tag.literal.parts.length ≤ Objects.Arrays.maxLength := by
      cases done.issued <;> assumption
    exact ⟨size,fun q mem => (done.compared q mem).project⟩

inductive CallsAll : State → Nat → List Tag → State → Prop where
  | done : CallsAll w n [] w
  | next : Invoked w n t i u → CallsAll u (n+1) ts endState →
      CallsAll w n (t::ts) endState

theorem all_iff {ts : List Tag} {w n} (start : Ready w n) :
    ts.all Tag.check = true ↔ ∃ t, CallsAll w n ts t := by
  induction ts generalizing w n with
  | nil => exact ⟨fun _ => ⟨_,.done⟩,fun _ => rfl⟩
  | cons tag ts ih =>
    rw [List.all_cons,Bool.and_eq_true,invoke_iff start]
    constructor
    · rintro ⟨⟨i,u,ran⟩,rest⟩
      obtain ⟨t,endStep⟩ := (ih (progress start ran.issued).1).mp rest
      exact ⟨t,.next ran endStep⟩
    · rintro ⟨t,done⟩
      cases done with
      | next ran rest => exact ⟨⟨_,_,ran⟩,(ih (progress start ran.issued).1).mpr ⟨_,rest⟩⟩

theorem CallsAll.leaves_ready {w n ts u} (ok : CallsAll w n ts u) (init : Ready w n) :
    Ready u (n+ts.length) := by
  induction ok with
  | done => exact init
  | @next w n tag i t ts u call rest ih =>
    rw [List.length_cons,Nat.add_comm ts.length,← Nat.add_assoc]
    exact ih (progress init call.issued).1

end JsProof.Test262.TemplateValues
