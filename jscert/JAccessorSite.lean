import JHeapThrower

/-!
The first two guards of red_spec_create_arguments_object_2_strict.
We derive the shape of both accessor arguments from the *first* guard.
Neither a later child derivation nor safety of the new descriptor is assumed.
-/
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Object identities survive the value conversion. Being an object alone
does not imply that the object has a call slot. -/
theorem object_accessor_arg (l : E .t_object_loc) (i : Nat) (hl : l.val = loc i) :
    Safe (F.value_object_1 l) ∧ (F.value_object_1 l).val.acc? = some (some i) := by
  have ok : l.val.ok = true := by simp [hl,loc,T.ok]
  refine ⟨total_value_object_1 l ok,?_⟩
  change (op {} "value_object" [l.val]).acc? = _
  rw [hl]
  have routeEq := r1015
  unfold route at routeEq
  simp only [op,loc,T.ok,List.all_cons,List.all_nil,Bool.and_true,List.length_cons,
    List.length_nil,routeEq]
  <;> rfl

/-- Pin the identity independently of the conversion to a getter or setter. -/
theorem thrower_identity : F.prealloc_throw_type_error_0.val = loc 73 := by
  change op {} "prealloc_throw_type_error" [] = _
  have routeEq := r432
  unfold route at routeEq
  simp only [op,List.all_nil,List.length_nil,routeEq]
  <;> rfl

theorem strict_accessor_arg (v : E .t_value)
    (first : v = F.value_object_1 F.prealloc_throw_type_error_0) :
    Safe v ∧ v.val.acc? = some (some 73) := by
  subst v
  exact object_accessor_arg _ _ thrower_identity

/-- The shape obligation at the actual call in guard 2, before binding its
result. Four other strict function/bind guards use the same construction. -/
theorem strict_accessor_site (v : E .t_value)
    (first : v = F.value_object_1 F.prealloc_throw_type_error_0) :
    Safe (F.attributes_accessor_intro_4 v v F.false_0 F.false_0) := by
  obtain ⟨hv,shape⟩ := strict_accessor_arg v first
  exact total_attributes_accessor_intro_4 _ _ _ _ hv.2 hv.2 total_false_0.2
    total_false_0.2 (some 73) (some 73) shape shape

/-- The implicit coercion to attributes matters. Check the value and both
flags as well as absence of internal errors. -/
theorem strict_accessor_bound (v : E .t_value) (a : E .t_attributes)
    (first : v = F.value_object_1 F.prealloc_throw_type_error_0)
    (second : a = F.attributes_accessor_intro_4 v v F.false_0 F.false_0) :
    Safe a ∧ a.val = .attr (.accessor (some 73) (some 73) false false) := by
  subst a
  have h := strict_accessor_site v first
  refine ⟨total_attributes_accessor_of_1 _ h.2,?_⟩
  have eq : (F.attributes_accessor_intro_4 v v F.false_0 F.false_0).val =
      T.attr (.accessor (some 73) (some 73) false false) := by
    obtain ⟨hv,shape⟩ := strict_accessor_arg v first
    have good := hv.2
    have hf := total_false_0.2
    have routeEq := r88
    unfold route at routeEq
    change op {} "attributes_accessor_intro" [v.val,v.val,F.false_0.val,F.false_0.val] = _
    simp only [op,good,hf,List.all_cons,List.all_nil,Bool.and_true,List.length_cons,
      List.length_nil,routeEq]
    have desc : descriptors "attributes_accessor_intro" [v.val,v.val,F.false_0.val,F.false_0.val] =
        some (T.attr (.accessor (some 73) (some 73) false false)) := by
      change (v.val.acc?.bind fun g => v.val.acc?.bind fun s => some (T.attr
        (.accessor g s (F.false_0.val == yes) (F.false_0.val == yes)))) = _
      rw [shape]
      rfl
    change (descriptors "attributes_accessor_intro" [v.val,v.val,F.false_0.val,F.false_0.val] <|>
      _).getD _ = _
    rw [desc]
    rfl
  change op {} "attributes_accessor_of" [(F.attributes_accessor_intro_4 v v F.false_0 F.false_0).val] = _
  rw [eq]
  simp only [op,T.ok,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl

theorem strict_accessor_callable (v : E .t_value)
    (first : v = F.value_object_1 F.prealloc_throw_type_error_0) :
    callSlot initial v.val = present (.node "call_prealloc" [loc 73]) := by
  subst v
  change callSlot initial (op {} "value_object" [F.prealloc_throw_type_error_0.val]) = _
  rw [thrower_identity]
  have shape : op {} "value_object" [loc 73] = loc 73 := by
    simp only [op,loc,T.ok,List.all_cons,List.all_nil,Bool.and_true]
    <;> rfl
  rw [shape,Heap.initial_thrower_call]

end JsProof.JSCert.Typed.Total
