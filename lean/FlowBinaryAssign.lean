import FlowBinaryLiteral
import FlowObjectAccept
import FlowRun

/-!
Assignment captures the target before the right-hand side. In a field
assignment, the final read-only check belongs to the post-RHS store.
An unbound identifier in strict mode still evaluates its RHS before a
reference error can be produced.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {name member : String} {q : Term} {f : Effect} {i : ObjectId}

def fieldWrite (strict : Bool) (i : ObjectId) (member : String) (v : V) : Term :=
  Flow.ObjectEffect.normal (Flow.ObjectEffect.lift fun h => dataSet h i (key member) v) fun ok =>
    if strict && !ok then raise .typeError else value v

theorem write_matches (strict : Bool) (i : ObjectId) (member : String) (v : V) :
    Implements sys (fieldWrite strict i member v) (writeField strict i member v) := by
  intro s result t
  rw [fieldWrite,Flow.ObjectEffect.normal_iff,writeField]
  cases write : dataSet s i (key member) v with
  | none =>
    constructor
    · rintro ⟨_,_,first,_⟩
      have same := Flow.Runs.action_iff.mp first
      rw [write] at same
      cases same
    · intro bad; cases bad
  | some pair =>
    obtain ⟨c,u⟩ := pair
    have seen {ok : Bool} {w} (first : Flow.Runs sys
        (Flow.ObjectEffect.lift fun h => dataSet h i (key member) v) s (.normal ok) w) :
        c = .normal ok ∧ u = w :=
      Prod.mk.inj (Option.some.inj (write.symm.trans (Flow.Runs.action_iff.mp first)))
    cases c with
    | normal ok =>
      constructor
      · rintro ⟨_,_,first,tail⟩
        obtain ⟨same,rfl⟩ := seen first
        cases same
        dsimp only [Bind.bind,Option.bind]
        split at tail
        · next stop => rw [ite_eq_left stop]; exact (raise_matches _).mp tail
        · next go => rw [ite_eq_right go]; exact (value_matches _).mp tail
      · intro tail
        refine ⟨ok,u,Flow.Runs.action_iff.mpr write,?_⟩
        dsimp only [Bind.bind,Option.bind] at tail
        split at tail
        · next stop => rw [ite_eq_left stop]; exact (raise_matches _).mpr tail
        · next go => rw [ite_eq_right go]; exact (value_matches _).mpr tail
    | _ =>
      constructor
      · rintro ⟨_,_,first,_⟩; cases (seen first).1
      · intro bad; cases bad

def toField (strict : Bool) (member : String) (rhs : Term) : V → Term
  | .object i => next rhs (fieldWrite strict i member)
  | _ => .blocked "field assignment needs an object"

theorem field_rhs (strict : Bool) (member : String) (base : V) (rhs : Implements sys q f) :
    Implements sys (toField strict member q base) (assignField strict member f base) := by
  cases base with
  | object i => exact next_matches rhs (write_matches strict i member)
  | _ => exact Implements.blocked _

def assignment (strict : Bool) (rhs : Term) : BinaryScript.Expr → Term
  | .property x member => next (readName x) (toField strict member rhs)
  | .name x => .read fun h =>
      let bound := (BinaryScript.lookup h x).isSome
      next rhs fun v => atom (store strict bound x v)
  | _ => .blocked "unsupported assignment target"

theorem assignment_matches (strict : Bool) (left : BinaryScript.Expr)
    (unused : Effect) (rhs : Implements sys q f) :
    Implements sys (assignment strict q left) (fun h => binary strict unused f h .set left) := by
  cases left with
  | property x member =>
    exact next_matches (read_matches x) fun base => field_rhs strict member base rhs
  | name x =>
    intro s result t
    rw [assignment,Flow.Runs.read_iff]
    exact next_matches rhs fun v => atom_matches (store strict (BinaryScript.lookup s x).isSome x v)
  | _ => exact Implements.blocked _

theorem field_captured (base : BinaryScript.lookup h name = some (.object i))
    (right : Flow.Runs sys q h (.ok v) t) :
    Flow.Runs sys (assignment strict q (.property name member)) h r u ↔
    Flow.Runs sys (fieldWrite strict i member v) t r u := by
  have seen : Flow.Runs sys (readName name) h (.ok (.object i)) h :=
    (read_matches name).mpr (by dsimp only [reference]; rw [base]; rfl)
  constructor
  · intro run
    rcases next_iff.mp run with ⟨_,bad,_⟩|⟨_,_,left,tail⟩
    · cases (seen.deterministic bad).1
    obtain ⟨same,rfl⟩ := seen.deterministic left
    cases same
    rcases next_iff.mp tail with ⟨_,bad,_⟩|⟨_,_,rhs,stored⟩
    · cases (right.deterministic bad).1
    obtain ⟨same,rfl⟩ := right.deterministic rhs
    cases same
    exact stored
  · intro stored
    exact next_iff.mpr (.inr ⟨_,_,seen,next_iff.mpr (.inr ⟨_,_,right,stored⟩)⟩)

end JsProof.Test262.BinaryComposition
