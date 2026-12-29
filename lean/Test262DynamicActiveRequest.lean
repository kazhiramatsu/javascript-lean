import Test262DynamicActiveRealm

/-!
EvaluateImportCall evaluates the specifier expression and optional literal first. Each level then creates its own native capability before ToString and attribute lookup. The host sees one empty-attributes request per evaluated level. Neither property lookup observes internal promise states.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicActive
open Values (Text)
open DynamicSyntax (Tail)

inductive Argument where
  | literal (text : Text)
  | promise (id : Nat)
  deriving Repr

def Argument.asText : Argument → Option Text
  | .literal text => some text
  | .promise _ => do
    let (.normal (.primitive (.text text)),_) ← Intrinsic.convert | none
    return text

def Argument.specifier : Argument → Text
  | .literal text => text
  | .promise _ => Intrinsic.promiseText

theorem coercion (a : Argument) : a.asText = some a.specifier := by
  cases a <;> rfl

structure Request where
  id : Nat
  argument : Argument
  name : Text
  attributes : List (Text × Text)
  deriving Repr

abbrev Tasks := Async.State Unit

structure Batch where
  tasks : Tasks := {}
  requests : List Request := []
  deriving Repr

def capability (a : Argument) (tail : Tail) (s : Batch) : Option (Nat × Batch) := do
  let id := s.tasks.fresh
  let next := s.tasks.alloc
  let name ← a.asText
  let attributes ← Intrinsic.options tail.options
  return (id,⟨next,s.requests ++ [⟨id,a,name,attributes⟩]⟩)

def submit (a : Argument) (s : Batch) : Nat × Batch :=
  let id := s.tasks.fresh
  (id,⟨s.tasks.alloc,s.requests ++ [⟨id,a,a.specifier,[]⟩]⟩)

theorem dispatched (a : Argument) (tail : Tail) (s : Batch) :
    capability a tail s = some (submit a s) := by
  rw [capability,coercion,Intrinsic.no_attributes]
  rfl

def issue : DynamicSyntax.Expr → Batch → Option (Nat × Batch)
  | .literal text tail,s => capability (.literal text) tail s
  | .nested inner tail,s => do
    let (id,t) ← issue inner s
    capability (.promise id) tail t

def ordinary : DynamicDormant.Host Batch
  | .evaluation expr => issue expr
  | _ => fun _ => none

def schedule : DynamicSyntax.Expr → Batch → Nat × Batch
  | .literal text _,s => submit (.literal text) s
  | .nested inner _,s =>
    submit (.promise (schedule inner s).1) (schedule inner s).2

theorem scheduled (e : DynamicSyntax.Expr) (s : Batch) : issue e s = some (schedule e s) := by
  induction e with
  | literal t tail => exact dispatched _ _ _
  | nested e tail ih =>
    rw [issue,ih]
    cases h : schedule e s with
    | mk i t => rw [schedule,h]; exact dispatched (.promise i) tail t

def names : DynamicSyntax.Expr → List Text
  | .literal text _ => [text]
  | .nested inner _ => names inner ++ [Intrinsic.promiseText]

theorem names_eq (e : DynamicSyntax.Expr) :
    names e = e.base :: List.replicate (e.depth-1) Intrinsic.promiseText := by
  induction e with
  | literal => rfl
  | nested inner _ ih =>
    rw [names,ih,DynamicSyntax.Expr.base,DynamicSyntax.Expr.depth,List.cons_append]
    have positive := inner.positive
    cases eq : inner.depth with
    | zero => rw [eq] at positive; cases positive
    | succ n =>
      change inner.base :: (List.replicate n Intrinsic.promiseText ++ [Intrinsic.promiseText]) =
        inner.base :: List.replicate (n+1) Intrinsic.promiseText
      rw [List.replicate_succ']

theorem scheduled_names (e : DynamicSyntax.Expr) (s : Batch) :
    (schedule e s).2.requests.map Request.name = s.requests.map Request.name ++ names e := by
  induction e with
  | literal text tail => rw [schedule,submit,List.map_append]; rfl
  | nested inner tail ih =>
    rw [schedule,submit,List.map_append,ih,names,List.append_assoc]
    rfl

theorem fresh (e : DynamicSyntax.Expr) (s : Batch) :
    (schedule e s).2.tasks.fresh = s.tasks.fresh + e.depth ∧
    (schedule e s).1+1 = (schedule e s).2.tasks.fresh := by
  induction e with
  | literal => exact ⟨rfl,rfl⟩
  | nested e tail ih => exact ⟨congrArg Nat.succ ih.1,rfl⟩

end JsProof.Test262.DynamicActive
