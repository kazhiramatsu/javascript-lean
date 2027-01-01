import FlowBindStages
import FlowConstructionRun

/-!
A comma expression performs GetValue twice. Neither a Reference Record
nor its base is passed to an enclosing call or delete. All the rules
below include both possible abrupt exits and their final heaps.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow
variable {m : Module} {s u t : World} {sys : Machine} {a b c : Expr}
  {r : Reply} {x : Val}

theorem Runs.comma_iff :
    Runs sys (eval m (.comma a b)) s r t ↔
      (∃ e, Runs sys (eval m a) s (.error e) t ∧ r = .error e) ∨
      (∃ v w, Runs sys (eval m a) s (.ok v) w ∧ Runs sys (eval m b) w r t) := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact Runs.then_iff (next := fun _ w z q => Runs sys (eval m b) w z q)
    (fun _ _ _ _ => Iff.rfl)

theorem Runs.comma (left : Runs sys (eval m a) s (.ok x) u)
    (right : Runs sys (eval m b) u r t) :
    Runs sys (eval m (.comma a b)) s r t :=
  comma_iff.mpr (.inr ⟨x,u,left,right⟩)

theorem Runs.comma_assoc :
    Runs sys (eval m (.comma (.comma a b) c)) s r t ↔
      Runs sys (eval m (.comma a (.comma b c))) s r t := by
  constructor
  · intro run
    rcases comma_iff.mp run with ⟨e,err,rfl⟩ | ⟨y,q,ab,last⟩
    · rcases comma_iff.mp err with ⟨_,h,eq⟩ | ⟨_,_,h,k⟩
      · exact comma_iff.mpr (.inl ⟨_,h,eq⟩)
      · exact h.comma (comma_iff.mpr (.inl ⟨_,k,rfl⟩))
    · rcases comma_iff.mp ab with ⟨_,_,bad⟩ | ⟨_,_,h,k⟩
      · cases bad
      · exact h.comma (k.comma last)
  · intro run
    rcases comma_iff.mp run with ⟨e,h,rfl⟩ | ⟨x,q,h,bc⟩
    · exact comma_iff.mpr (.inl ⟨e,comma_iff.mpr (.inl ⟨e,h,rfl⟩),rfl⟩)
    · rcases comma_iff.mp bc with ⟨e,k,rfl⟩ | ⟨_,_,k,last⟩
      · exact comma_iff.mpr (.inl ⟨e,h.comma k,rfl⟩)
      · exact (h.comma k).comma last

/-- Any normal operand is a value, even when the final source expression
is a member access. -/
theorem Runs.comma_value_iff {o : Operand} :
    Runs sys (evaluate m (.comma a b)) s (.ok o) t ↔
      ∃ v, Runs sys (eval m (.comma a b)) s (.ok v) t ∧ o = .value v := by
  rw [evaluate]
  constructor
  · intro run
    obtain ⟨tag,w,left,rest⟩ := Runs.bind_iff.mp run
    cases tag with
    | error => cases rest
    | ok =>
      obtain ⟨tag,q,right,last⟩ := Runs.bind_iff.mp rest
      cases tag with
      | error => cases last
      | ok v => cases last; exact ⟨v,left.comma right,rfl⟩
  · rintro ⟨v,run,rfl⟩
    rcases comma_iff.mp run with ⟨_,_,bad⟩ | ⟨_,_,left,right⟩
    · cases bad
    · exact left.thenDo right.rvalue

theorem Runs.comma_call {args : List Expr} {vs : List Val}
    {w : World} (got : Runs sys (eval m (.comma a b)) s (.ok x) u)
    (params : Runs sys (arguments m args) u (.ok vs) w)
    (invoked : Runs sys (Act.invoke x .undef vs) w r t) :
    Runs sys (eval m (.call (.comma a b) args)) s r t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  apply (Runs.comma_value_iff.mpr ⟨x,got,rfl⟩).thenDo
  exact Runs.thenDo (a := x) .done (params.thenDo invoked)

theorem Runs.comma_delete (got : Runs sys (eval m (.comma a b)) s (.ok x) t) :
    Runs sys (eval m (.delete (.comma a b))) s (.ok (flag true)) t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact (Runs.comma_value_iff.mpr ⟨x,got,rfl⟩).thenDo .done

end JsProof.Flow
