import FlowLinear
import Test262DynamicActiveRequest

/-!
An import expression allocates a capability before coercion, reads
the attributes and appends one request. A nested expression provides
the argument promise for the next level. The caller's environment is
framed throughout, independently of the number of levels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicActiveComposition
open DynamicActive (Argument Batch Request Tasks)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

abbrev Code (σ : Type) := Flow.Linear.Code (σ × Batch)
variable {σ : Type}

def allocate : Code σ Nat :=
  .read fun (x,s) =>
    .write (x,{s with tasks := s.tasks.alloc}) (.done s.tasks.fresh)

def capability (a : Argument) (options : Bool) : Code σ Nat :=
  allocate.bind fun id =>
    .read fun _ => fetch a.asText fun name =>
      .read fun _ => fetch (DynamicActive.Intrinsic.options options) fun attrs =>
        .read fun (x,s) =>
          .write (x,{s with requests := s.requests ++ [⟨id,a,name,attrs⟩]}) (.done id)

theorem capability_eq (a : Argument) (options : Bool) (x : σ) (s : Batch) :
    effect (capability a options) (x,s) =
      some ((DynamicActive.submit a s).1,x,(DynamicActive.submit a s).2) := by
  rw [capability,Flow.Linear.sequence,DynamicActive.coercion,DynamicActive.Intrinsic.no_attributes]
  rfl

def issue : DynamicSyntax.Expr → Code σ Nat
  | .literal text tail => capability (.literal text) tail.options
  | .nested inner tail => (issue inner).bind fun id => capability (.promise id) tail.options

theorem issue_eq (e : DynamicSyntax.Expr) (x : σ) (s : Batch) :
    effect (issue e) (x,s) =
      some ((DynamicActive.schedule e s).1,x,(DynamicActive.schedule e s).2) := by
  induction e with
  | literal => exact capability_eq _ _ _ _
  | nested inner tail ih =>
    rw [issue,Flow.Linear.sequence,ih]
    exact capability_eq (.promise (DynamicActive.schedule inner s).1) tail.options x
      (DynamicActive.schedule inner s).2

variable {e : DynamicSyntax.Expr} {x y : σ} {s t : Batch} {id : Nat}

theorem issue_iff : Runs machine (issue e) (x,s) id (y,t) ↔
    x = y ∧ DynamicActive.issue e s = some (id,t) := by
  rw [Flow.Linear.runs_iff,issue_eq,DynamicActive.scheduled]
  cases DynamicActive.schedule e s with
  | mk i u =>
    constructor
    · intro eq; cases eq; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,eq⟩; cases eq; rfl

theorem issued (h : Runs machine (issue e) (x,s) id (y,t)) :
    x = y ∧ t.requests.map Request.name =
      s.requests.map Request.name ++ e.base :: List.replicate (e.depth-1)
        DynamicActive.Intrinsic.promiseText ∧
    t.tasks.fresh = s.tasks.fresh + e.depth ∧ id + 1 = t.tasks.fresh := by
  obtain ⟨framed,eq⟩ := issue_iff.mp h
  rw [DynamicActive.scheduled] at eq
  have same := Option.some.inj eq
  have names := DynamicActive.scheduled_names e s
  have fresh := DynamicActive.fresh e s
  rw [same,DynamicActive.names_eq] at names
  rw [same] at fresh
  exact ⟨framed,names,fresh⟩

theorem entered (h : Runs machine (issue e) (x,s) id (y,t)) :
    t.requests ≠ [] ∧ s.tasks.fresh < t.tasks.fresh := by
  obtain ⟨_,names,more,_⟩ := issued h
  constructor
  · intro empty
    rw [empty,List.map_nil] at names
    have impossible := congrArg List.length names
    rw [List.length_append,List.length_cons,List.length_nil] at impossible
    exact Nat.succ_ne_zero _ impossible.symm
  · rw [more]
    exact Nat.lt_add_of_pos_right e.positive

end JsProof.Test262.DynamicActiveComposition
