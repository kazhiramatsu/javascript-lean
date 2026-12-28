import Test262AsyncYieldTicksLookupRules

/-!
A return issued while a yield is pending waits in the request queue.
After the yield, the generator reads the argument's then property.
The missing-return branch looks up return on the delegate and awaits
the argument again. Both lookups pass their resulting heaps forward.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldTicks
open Async (Outcome unitResult)

inductive Initial : Form → State → Ops → Prop
  | endings : Initial .endings {replies := [complete undef,complete undef]}
      (timer .endings ++ [
        .alloc,settle 5 (packet 0),.alloc,.on 5 (.observer 0 6 .g1),
        .alloc,settle 7 (packet 1),.alloc,.on 7 (.observer 1 8 .g2),
        .alloc,.alloc,settle 10 undef,.on 10 (.resume (.explicit 9 2)),
        .alloc,.on 9 (.observer 2 11 .g3),
        .alloc,.alloc,settle 13 undef,.on 13 (.resume (.explicit 12 3)),
        .alloc,.on 12 (.observer 3 14 .g4)])
  | plain : Initial .plain {heap := specimen [.start],pending := some ⟨7,.object 0⟩}
      (timer .plain ++ [.alloc,.alloc,settle 6 (num 123),.on 6 (.resume (.initial 5 false)),.alloc])
  | delegate : Initial .delegated {heap := specimen [.start],pending := some ⟨8,.object 0⟩}
      (timer .delegated ++ [.alloc,.alloc,settle 7 (.object 2),.on 7 (.resume (.initial 6 true)),.alloc])

theorem initial_iff {f s ops} : launch f = some (s,ops) ↔ Initial f s ops := by
  constructor
  · intro h
    cases f <;> cases h
    · exact .endings
    · exact .plain
    · exact .delegate
  · intro h; cases h <;> rfl

def nextData (s : State) (h : Store) (first : Async.Value) : State :=
  {s with heap := h,pending := none,replies := s.replies ++ [⟨first,false⟩]}

inductive Supply (fresh : Nat) (s : State) (base : Nat) (d : Bool) (v : Async.Value) :
    State → Ops → Prop
  | first {h first arg t ops} : v = operand d → ReadResult s d h first →
      s.pending = some ⟨base+2,arg⟩ →
      Suspend fresh (.argument base d) arg (nextData s h first) t ops →
      Supply fresh s base d v t (settle base (packet 0) :: ops)

theorem supply_iff {f s base d v t ops} :
    yieldStep f s base d v = some (t,ops) ↔ Supply f s base d v t ops := by
  constructor
  · intro h
    unfold yieldStep at h
    obtain ⟨_,eq,h⟩ := AsyncEdge.bind_some h
    obtain ⟨⟨_,_⟩,read,h⟩ := AsyncEdge.bind_some h
    obtain ⟨⟨request,arg⟩,pending,h⟩ := AsyncEdge.bind_some h
    obtain ⟨_,id,h⟩ := AsyncEdge.bind_some h
    obtain ⟨⟨_,_⟩,step,finish⟩ := AsyncEdge.bind_some h
    have same : request = base+2 := Nat.eq_of_beq_eq_true (AsyncEdge.guard_true id)
    subst request
    cases finish
    exact .first ((Async.Value.same_iff ..).mp (AsyncEdge.guard_true eq))
      (firstValue_iff.mp read) pending (suspend_iff.mp step)
  · rintro ⟨eq,result,pending,step⟩
    have same := (Async.Value.same_iff ..).mpr eq
    have p := suspend_iff.mpr step
    unfold nextData at p
    rw [yieldStep,AsyncEdge.allowed same,firstValue_iff.mpr result]
    dsimp only [respond,bind,Option.bind]
    rw [pending]
    dsimp only [bind,Option.bind]
    rw [AsyncEdge.allowed (show (base+2 == base+2) = true from Nat.beq_refl _)]
    dsimp only [bind,Option.bind]
    rw [p]
    rfl

inductive Returning (fresh : Nat) (s : State) (base : Nat) (v : Async.Value) :
    Bool → State → Ops → Prop
  | direct : Returning fresh s base v false {s with replies := s.replies ++ [⟨v,true⟩]}
      [settle (base+2) (packet 1)]
  | missing {h t ops} : Lookup s.heap 1 "return" .undef h →
      Suspend fresh (.missing base) v {s with heap := h} t ops →
      Returning fresh s base v true t ops

theorem returning_iff {f s base d v t ops} :
    returning f s base d v = some (t,ops) ↔ Returning f s base v d t ops := by
  constructor
  · intro h
    cases d with
    | false => cases h; exact .direct
    | true =>
      change (missingReturn s.heap >>= _) = _ at h
      obtain ⟨_,found,next⟩ := AsyncEdge.bind_some h
      exact .missing (read_iff.mp found) (suspend_iff.mp next)
  · intro h
    cases h with
    | direct => rfl
    | missing r k =>
      rw [returning,missingReturn,read_iff.mpr r]
      exact suspend_iff.mpr k

inductive Resume (fresh : Nat) (s : State) (v : Async.Value) : Await → State → Ops → Prop
  | initial {base d t ops} : Supply fresh s base d v t ops → Resume fresh s v (.initial base d) t ops
  | argument {base d t ops} : Returning fresh s base v d t ops →
      Resume fresh s v (.argument base d) t ops
  | missing {base} : Resume fresh s v (.missing base)
      {s with replies := s.replies ++ [⟨v,true⟩]} [settle (base+2) (packet 1)]
  | explicit {req id} : Resume fresh s v (.explicit req id)
      {s with replies := s.replies ++ [⟨v,true⟩]} [settle req (packet id)]

theorem resume_iff {f s v k t ops} : resume f s v k = some (t,ops) ↔ Resume f s v k t ops := by
  constructor
  · intro h
    cases k with
    | initial => exact .initial (supply_iff.mp h)
    | argument => exact .argument (returning_iff.mp h)
    | missing => cases h; exact .missing
    | explicit => cases h; exact .explicit
  · intro h
    cases h with
    | initial k => exact supply_iff.mpr k
    | argument k => exact returning_iff.mpr k
    | _ => rfl

end JsProof.Test262.AsyncYieldTicks
