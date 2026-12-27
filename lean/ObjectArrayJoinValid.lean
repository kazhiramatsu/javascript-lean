import ObjectArrayJoinDispatch

/-! Preserve the representable-string boundary from the value model. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayJoin
open Values

variable {S : Type}

def ValidText (ops : Ops S) : Prop :=
  ∀ {h x s t}, ops.text h x = some (.normal s,t) → Text.Valid s

variable {ops : Ops S} {h t : Heap S} {receiver separator : Value} {k work : Nat}
  {p : Plan} {s a : Text}

theorem ValidText.delimited (valid : ValidText ops)
    (ok : delimiter ops h separator = some (.normal s,t)) : Text.Valid s := by
  cases separator with
  | symbol | object => exact valid ok
  | primitive d =>
    cases d with
    | undef => cases ok; exact Text.valid_singleton.mpr (by decide)
    | _ => exact valid ok

theorem ValidText.part (valid : ValidText ops) {v : Value}
    (ok : element ops h v = some (.normal s,t)) : Text.Valid s := by
  cases v with
  | symbol | object => exact valid ok
  | primitive d =>
    cases d with
    | undef | null => cases ok; exact fun _ m => by cases m
    | _ => exact valid ok

theorem ValidText.advanced (valid : ValidText ops) (sep : Text.Valid p.separator)
    (acc : Text.Valid a) (ok : advance ops p h k a = some (.normal s,t)) :
    Text.Representable s := by
  obtain ⟨front,part,pre,found,last⟩ := advance_iff.mp ok
  obtain ⟨v,u,_,converted⟩ := read_normal.mp found
  refine append_valid last ?_ (valid.part converted)
  rw [lead_eq pre]
  split
  · exact acc
  · exact Text.valid_append.mpr ⟨acc,sep⟩

theorem ValidText.visited (valid : ValidText ops) (sep : Text.Valid p.separator)
    (acc : Text.Representable a) (steps : Visits ops p h k a (.normal s,t) work) :
    Text.Representable s := by
  generalize eq : (Completion.normal s,t) = out at steps
  induction steps with
  | done => cases eq; exact acc
  | typeError | thrown => cases eq
  | more _ hit _ ih => exact ih (valid.advanced sep acc.1 hit) eq

theorem ValidText.returned (valid : ValidText ops)
    (ran : Executes ops h receiver separator (.normal s,t) work) : Text.Representable s := by
  cases ran with
  | ready prepared steps =>
    obtain ⟨_,_,_,_,ok⟩ := snapshot_iff.mp prepared
    exact valid.visited (valid.delimited ok) ⟨fun _ bad => (by cases bad),Nat.zero_le _⟩ steps

end JsProof.Objects.ArrayJoin
