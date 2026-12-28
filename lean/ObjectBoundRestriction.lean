import ObjectBoundProperties

/-! The restricted properties are inherited ordinary accessors. Both
the read and write use the original receiver and the same realm's
%ThrowTypeError%. The exception precedes strict-assignment conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundProperties

variable {S : Type} {h : Heap S} {i parent thrower : ObjectId} {o p : Object}
  {call : Calls S} {k : Key}

structure Chain (h : Heap S) (i parent : ObjectId) (k : Key) (thrower : ObjectId) : Prop where
  receiver : ∃ o, h.node i = some o ∧ o.own k = none ∧ o.prototype = some parent
  owner : ∃ p, h.node parent = some p ∧ p.own k = some (forbidden thrower)

theorem initialized_chain {arity captured root : Nat} {s : Values.Text}
    (slot : h.node i = some (make (some parent) arity captured s))
    (proto : h.node parent = some (intrinsic root thrower)) (r : Restricted) :
    Chain h i parent r.key thrower :=
  ⟨⟨_,slot,not_restricted r,rfl⟩,⟨_,proto,inherited r root thrower⟩⟩

theorem searched (path : Chain h i parent k thrower) (fuel : Nat) :
    Search h i k (fuel+2) (some ⟨parent,forbidden thrower⟩) := by
  obtain ⟨⟨_,slot,absent,next⟩,⟨_,proto,own⟩⟩ := path
  exact .parent slot absent next (.own proto own)

theorem read_throws (path : Chain h i parent k thrower)
    (raised : call thrower (.object i) [] h = (.typeError,h)) (fuel : Nat) :
    Objects.get call h i k (.object i) (fuel+2) = some (.typeError,h) := by
  have ok : Get call h i k (.object i) (fuel+2) (call thrower (.object i) [] h) :=
    ⟨_,searched path fuel,.getter⟩
  rw [raised] at ok
  exact get_iff.mp ok

theorem write_throws (path : Chain h i parent k thrower) (value : Value)
    (raised : call thrower (.object i) [value] h = (.typeError,h)) (fuel : Nat) :
    Objects.set call h i k value (.object i) (fuel+2) = some (.typeError,h) := by
  have ok : Set call h i k value (.object i) (fuel+2)
      (Outcome.map (fun _ => true) (call thrower (.object i) [value] h)) :=
    ⟨_,searched path fuel,.setter⟩
  rw [raised] at ok
  exact set_iff.mp ok

end JsProof.Objects.BoundProperties
