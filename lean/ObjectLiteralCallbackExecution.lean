import ObjectLiteralCallbackBudget

/-! Three-way result for capture-free, correctly parsed literal patterns.
The regexp allocates actual capture arrays. The strict replacer checks
each receiver and consumes the explicit arguments. Inclusion of argument
and result bounds keeps oversize replacement paths out of this theorem. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralCallback
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open Replacement (Replaced applyText positions)

variable {S : Type} {s q out : Text} {b : Body} {n : Nat}
  {ops : RegExpExec.Ops S} {box : RegExpReplace.Boxer S} {h : Heap S}
  {budget proto id : Nat}

theorem literal_size (ok : Fits n s) : Fits (n+n) (literal s) := by
  suffices bound : Fits (s.length+s.length) (literal s) from
    bound.weaken (Nat.add_le_add ok.2 ok.2)
  have valid := ok.1
  clear ok
  induction s with
  | nil => exact ⟨valid,Nat.le_refl _⟩
  | cons c rest ih =>
    have v : Text.Valid ([c] ++ rest) := valid
    obtain ⟨unit,tail⟩ := Text.valid_append.mp v
    have single : Fits 1 [c] := ⟨unit,Nat.le_refl _⟩
    have more := ih tail
    rw [List.length_cons,Nat.succ_add,Nat.add_succ,literal]
    split
    next yes =>
      subst c
      have pair := single.join (single.join more)
      rw [Nat.add_comm 1 (rest.length+rest.length),Nat.add_comm 1] at pair
      exact pair
    next =>
      have first := single.join more
      rw [Nat.add_comm] at first
      exact first.weaken (Nat.le_succ _)

theorem template_size (body : b.Fits n) (fit : n+n ≤ ArraySearch.limit) :
    Text.Representable b.template := by
  cases b with
  | constant v => exact (literal_size body).allowed fit
  | slice p twice =>
    apply allowed_iff.mp
    cases twice <;> cases p <;> rfl

structure Agreed (ops : RegExpExec.Ops S) (box : RegExpReplace.Boxer S)
    (budget proto id : Nat) (h : Heap S) (s q : Text) (b : Body) (out : Text) : Prop where
  input : Text.Representable s
  search : Text.Representable q
  template : Text.Representable b.template
  output : Text.Representable out
  plain : Replaced .all s q b.template out
  regex : LiteralReplace.Executed ops box budget proto h s q b.template out
  callback : Functional.Executed (methods id b) .all (job id s q) h (trace h s q out)

theorem agree (fuel : 0 < ops.fuel) (src : Fits n s) (pat : Fits n q) (body : b.Fits n)
    (room : n < ArraySearch.limit) (fit : n+n ≤ ArraySearch.limit)
    (enough : cost n (n+1) ≤ ArraySearch.limit) :
    Agreed ops box budget proto id h s q b (applyText .all s q b.template) := by
  have input := src.allowed (Nat.le_of_lt room)
  have search := pat.allowed (Nat.le_of_lt room)
  have size := (output_size src pat body (Nat.le_of_lt room)).allowed enough
  exact ⟨input,search,template_size body fit,size,Replacement.apply_iff.mp rfl,
    LiteralReplace.matches_string ops box budget proto h b.template fuel
      (Nat.lt_of_le_of_lt src.2 room) search,callbacks (b := b) id h input search size⟩

theorem Agreed.unique (ok : Agreed ops box budget proto id h s q b out) :
    out = applyText .all s q b.template := (Replacement.apply_iff.mpr ok.plain).symm

theorem Agreed.absent (ok : Agreed ops box budget proto id h s q b out)
    (miss : ∀ i, ¬At s q i) : out = s := ok.unique.trans (Replacement.unchanged miss .all _)

end JsProof.Objects.LiteralCallback
