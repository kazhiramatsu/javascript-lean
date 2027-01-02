import JModelLegacyParts

/-!
Read the own descriptor first. A data descriptor or a missing getter
on an existing descriptor stops the walk. Only a missing descriptor
calls the prototype operation on the updated store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Objects (Heap ObjectId Key Descriptor Outcome)
open Objects.Legacy (Operations Method Action Side)
open Flow (Plan Runs System)
open Flow.ObjectEffect (Code next chain lift atomic)
open Flow.Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {ops : Operations S} {h t : Heap S} {out : Objects.Completion Objects.Value}
variable {p : Parts S Q R} {side : Side} {i n : Nat} {k : Key}

def visit (p : Parts S Q R) (side : Side) (k : Key) (i : ObjectId)
    (again : ObjectId → Code S Q R Objects.Value) : Code S Q R Objects.Value :=
    next (p.own i k) fun
      | some d => .done (.normal (side.select d))
      | none => next (p.parent i) fun
        | none => .done (.normal .undef)
        | some j => again j

def search (p : Parts S Q R) (side : Side) (k : Key) :
    Nat → ObjectId → Code S Q R Objects.Value
  | 0,_ => .blocked "prototype walk exhausted its bound"
  | n+1,i =>
    visit p side k i (search p side k n)

theorem searches (ok : Matches sys ops p) :
    Implements sys (search p side k n i) (fun h => Objects.Legacy.lookup ops side k h i n) := by
  induction n generalizing i with
  | zero => exact Implements.blocked _
  | succ n ih =>
    let parent : Option ObjectId → Heap S → Option (Outcome S Objects.Value) := fun j h => match j with
      | none => some (.normal .undef,h)
      | some j => Objects.Legacy.lookup ops side k h j n
    let found : Option Descriptor → Heap S → Option (Outcome S Objects.Value) := fun d h => match d with
      | some d => some (.normal (side.select d),h)
      | none => Objects.Compound.chain (ops.parent h i) parent
    rw [search,visit]
    have rest : ∀ desc, Implements sys
        (match desc with
        | some d => .done (.normal (side.select d))
        | none => next (p.parent i) fun
          | none => .done (.normal .undef)
          | some j => search p side k n j) (found desc) := by
      intro d
      cases d with
      | some => exact Implements.done _
      | none =>
        apply chain (ok.parent i) (g := parent)
        intro j
        cases j with
        | none => exact Implements.done _
        | some j => exact ih (i := j)
    intro start value finish
    rw [chain (ok.own i k) rest]
    dsimp only
    rw [Objects.Legacy.lookup,Objects.Compound.chain]
    cases ops.own start i k with
    | none => exact Iff.rfl
    | some pair =>
      obtain ⟨c,u⟩ := pair
      cases c with
      | typeError | throwValue => exact Iff.rfl
      | normal d =>
        cases d with
        | some => exact Iff.rfl
        | none =>
          dsimp only [found,Bind.bind,Option.bind,Objects.Outcome.bind,Objects.Compound.chain]
          cases ops.parent u i with
          | none => exact Iff.rfl
          | some pair =>
            obtain ⟨c,v⟩ := pair
            cases c with
            | typeError | throwValue => exact Iff.rfl
            | normal j => cases j <;> exact Iff.rfl

theorem found_iff (ok : Matches sys ops p) :
    Runs sys (search p side k n i) h out t ↔
      Objects.Legacy.Lookup ops side k h i n (out,t) :=
  (searches ok).trans Objects.Legacy.lookup_iff

end JsProof.JSCert.Registered.Accessors
