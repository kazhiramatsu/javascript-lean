import Test262WithScope

/-!
Hoisting and resolution laws. A var binding exists before evaluation,
even when a with environment later receives its initializer. User
assignments preserve the attributes of an existing binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s : World} {ctx : Context} {i : ObjectId} {x y : String}
  {r : Record} {cell : Cell} {cells : Cells} {scope : Chain}

namespace Cells

theorem self (x : String) : (x == x) = true := decide_eq_true rfl

theorem other (h : y ≠ x) : (y == x) = false := decide_eq_false h

theorem fresh (missing : Cells.find cells x = none) (v : V) :
    Cells.find (put cells x v) x = some ⟨x,v,true⟩ := by
  induction cells with
  | nil => rw [put,Cells.find,self]; rfl
  | cons c cs ih =>
    rw [Cells.find] at missing
    cases a : c.name == x <;> rw [a] at missing
    · rw [put,a]
      change Cells.find (c::put cs x v) x = _
      rw [Cells.find,a]; exact ih missing
    · cases missing

theorem preserve (entry : Cells.find cells x = some cell) (v : V) :
    Cells.find (put cells x v) x = some {cell with value := v} := by
  induction cells with
  | nil => cases entry
  | cons c cs ih =>
    rw [Cells.find] at entry
    cases a : c.name == x <;> rw [a] at entry
    · rw [put,a]
      change Cells.find (c::put cs x v) x = _
      rw [Cells.find,a]; exact ih entry
    · cases entry
      rw [put,a]
      change Cells.find ({cell with value := v}::cs) x = _
      rw [Cells.find]
      change (if cell.name == x then _ else _) = _
      rw [a]; rfl

theorem stable (entry : Cells.find cells x = some cell) (names : List String) :
    Cells.find (reserve cells names) x = some cell := by
  induction names generalizing cells with
  | nil => exact entry
  | cons y ys ih =>
    rw [reserve]
    apply ih
    cases current : Cells.find cells y with
    | some => exact entry
    | none =>
      have ne : y ≠ x := by
        intro e
        cases e; rw [entry] at current; cases current
      change Cells.find (⟨y,.undef,false⟩::cells) x = _
      rw [Cells.find]
      change (if y == x then _ else _) = _
      rw [other ne]; exact entry

theorem declared {xs : List String} (member : x ∈ xs)
    (absent : Cells.find cells x = none) :
    Cells.find (reserve cells xs) x = some ⟨x,.undef,false⟩ := by
  induction xs generalizing cells with
  | nil => cases member
  | cons y ys ih =>
    rw [reserve]
    by_cases e : y = x
    · cases e; rw [absent]
      apply stable
      change Cells.find (⟨_,_,_⟩::cells) _ = _
      rw [Cells.find,self]; rfl
    · cases member with
      | head => exact False.elim (e rfl)
      | tail _ mem =>
        apply ih mem
        cases current : Cells.find cells y with
        | some => exact absent
        | none =>
          change Cells.find (⟨y,.undef,false⟩::cells) x = _
          rw [Cells.find]
          change (if y == x then _ else _) = _
          rw [other e]; exact absent

end Cells

theorem var_binding {code : Stmt} (declared : x ∈ code.vars) :
    Cells.find (Cells.reserve [] code.vars) x = some ⟨x,.undef,false⟩ :=
  Cells.declared declared rfl

theorem first_frame (record : s.record i = some r) (entry : Cells.find r.cells x = some cell) :
    s.resolve x (i::scope) = some ⟨x,some i⟩ := by
  rw [World.resolve]; refine repack record ?_
  rw [entry]; rfl

theorem outer_frame (record : s.record i = some r) (absent : Cells.find r.cells x = none) :
    s.resolve x (i::scope) = s.resolve x scope := by
  rw [World.resolve,record]
  change (if (Cells.find r.cells x).isSome then _ else _) = _
  rw [absent]; rfl

theorem var_initializer (record : s.record i = some r) (entry : Cells.find r.cells x = some cell) :
    s.target {ctx with scopes := i::ctx.scopes} (.initialize x) = some (some ⟨x,some i⟩) :=
  repack (first_frame record entry) rfl

theorem with_preserves_this :
    s.target {ctx with scopes := i::ctx.scopes} (.store (.self x)) =
      some (some ⟨x,some ctx.receiver⟩) := rfl

theorem absent_creates_global (v : V) (unknown : builtin x = none) :
    s.store v (some ⟨x,none⟩) =
      some {s with global := Cells.put s.global x v} := by
  change s.write 0 x v = _
  rw [World.write]
  refine repack (show s.record 0 = some ⟨.global,s.global,0⟩ from rfl) ?_
  rw [unknown]; rfl
end JsProof.Test262.WithScope
