import FlowWritePattern

/-!
Run loop iterations and the following statements on the heap left by
the previous step. Abrupt completion closes the outer iterator. The
observation handler is entered only on an actual language exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AssignmentComposition
open Destructuring
open Destructuring.Write (Destination)
open BindingComposition (Code machine Exact next atomStep atomic value chain unavailable)

open BindingComposition (protecting protect_exact closed)

def many {A : Type} (op : A → Code Unit) : List A → Code Unit
  | [] => .done (.ok ())
  | x :: xs => next (op x) fun _ => many op xs

theorem many_exact {A : Type} {op : A → Code Unit} {f : A → Action Unit}
    (ok : ∀ a, Exact machine (op a) (f a)) (xs : List A) :
    Exact machine (many op xs) (commands f xs) := by
  induction xs with
  | nil => exact value ()
  | cons x xs ih =>
    rw [many,commands]
    exact chain (ok _) fun _ => ih

def check (h : Bool) : Write.Observation → Code Unit
  | .basic t => .send (.check h t)
  | other => atomStep (Write.observe h other)

theorem check_exact (h : Bool) (t : Write.Observation) :
    Exact machine (check h t) (Write.observe h t) := by
  cases t with
  | basic t => exact BindingComposition.test_exact h t
  | _ => exact atomic _

def body (d h : Bool) (p : Write.Program) (v : Destructuring.Value) : Code Unit :=
  next (pattern d 24 p.target v) fun _ => many (check h) p.body

theorem body_exact (d h : Bool) (p : Write.Program) (v : Destructuring.Value) :
    Exact machine (body d h p v) (Write.iteration d h p v) := by
  rw [body,Write.iteration,Write.pattern]
  exact chain (pattern_exact d 24 _ _) fun _ => many_exact (check_exact h) _

def loop (perform : Destructuring.Value → Code Unit) : List Destructuring.Value → Code Unit
  | [] => next (atomStep (step true (.array []))) fun
      | none => .done (.ok ())
      | _ => .blocked "iterator not exhausted"
  | v :: vs => next (atomStep (step true (.array (v :: vs)))) fun
      | some (item,c) => protecting c (perform item) (loop perform vs)
      | _ => .blocked "expected iterator value"

theorem loop_exact {op : Destructuring.Value → Code Unit}
    {f : Destructuring.Value → Action Unit} (ok : ∀ v, Exact machine (op v) (f v))
    (xs : List Destructuring.Value) : Exact machine (loop op xs) (Write.repeatFor f xs) := by
  induction xs with
  | nil =>
    rw [loop,Write.repeatFor]
    apply chain (atomic _)
    intro item
    cases item with
    | none => exact value ()
    | some => exact unavailable
  | cons v vs ih =>
    rw [loop,Write.repeatFor]
    apply chain (atomic _)
    intro item
    cases item with
    | none => exact unavailable
    | some pair =>
      obtain ⟨_,c⟩ := pair
      exact protect_exact c closed (ok _) ih

def forOf (d h : Bool) (p : Write.Program) : Code Unit :=
  next (atomStep (expression "" p.argument)) fun v =>
    next (atomStep (acquire v)) fun
      | .array xs => loop (body d h p) xs
      | _ => .blocked "unsupported outer iterator"

theorem forOf_exact (d h : Bool) (p : Write.Program) :
    Exact machine (forOf d h p) (Write.forEach d h p) := by
  rw [forOf,Write.forEach]
  apply chain (atomic _)
  intro _
  apply chain (atomic _)
  intro c
  cases c with
  | array => exact loop_exact (body_exact d h p) _
  | _ => exact unavailable

def evaluate (d h : Bool) (p : Write.Program) : Code Unit :=
  match p.statement with
  | .assign none => next (assign d p.target p.argument) fun _ => .done (.ok ())
  | .assign (some x) =>
    next (atomStep (Write.resolve d x)) fun dest =>
      next (assign d p.target p.argument) fun v => atomStep (Write.put v dest)
  | .forOf => forOf d h p

theorem evaluate_exact (d h : Bool) (p : Write.Program) :
    Exact machine (evaluate d h p) (Write.evaluate d h p) := by
  rw [evaluate,Write.evaluate]
  cases p.statement with
  | forOf => exact forOf_exact d h p
  | assign x =>
    cases x with
    | none => exact chain (assign_exact _ _ _) fun _ => value ()
    | some x =>
      exact chain (atomic _) fun _ => chain (assign_exact _ _ _) fun _ => atomic _

def statement (d h : Bool) (p : Write.Program) : Code Unit :=
  next (evaluate d h p) fun _ => many (check h) p.following

theorem statement_exact (d h : Bool) (p : Write.Program) :
    Exact machine (statement d h p) (Write.statementBody d h p) := by
  rw [statement,Write.statementBody]
  exact chain (evaluate_exact _ _ _) fun _ => many_exact (check_exact h) _

def attempt (d h : Bool) (p : Write.Program) : Code Unit :=
  match p.expected with
  | none => statement d h p
  | some e => BindingComposition.observe e (statement d h p)

theorem attempt_exact (d h : Bool) (p : Write.Program) :
    Exact machine (attempt d h p) (Write.attempt d h p) := by
  rw [attempt,Write.attempt]
  cases p.expected with
  | none => exact statement_exact d h p
  | some e => exact BindingComposition.observation e (statement_exact d h p)

end JsProof.Test262.AssignmentComposition
