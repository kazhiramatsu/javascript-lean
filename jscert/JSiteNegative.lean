import JSiteBinding
import JProofStore
import JGuardFacts

/-!
Negated tests at call and brand checks. A successful guard using negation
must be distinguished from a failed primitive operation. For the universal
checks it is sufficient to inspect clean witnesses: every positive witness
is clean, and every negative answer on that restricted domain is exactly
the represented Boolean false. These statements make no claim that all
possible candidates are clean.
-/
namespace JsProof.JSCert.Typed.Negatives
open Concrete Total Total.Site
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false

theorem rejected {k : String} {xs : List T} {b : Bool}
    (r : route k xs.length = some (k,xs.length,"compute"))
    (answer : compute {} k xs = some (flag b))
    (valid : (op {} k xs).ok = true) :
    (¬ op {} k xs = yes) ↔ op {} k xs = no := by
  have clean := inputs _ _ valid
  unfold route at r
  cases b <;> simp [op,clean,r,answer,yes,no,flag]

theorem callable (s : E .t_state) (x : E .t_value) (ok : Safe (F.is_callable_2 s x)) :
    (¬ holds (F.is_callable_2 s x)) ↔ (F.is_callable_2 s x).val = no :=
  rejected (k:="is_callable") (xs:=[s.val,x.val])
    (b:=(callSlot s.val x.val).tag == "Some") r300 rfl ok.2

theorem visible (k : E .t_string) (s : E .t_state) (v : E .t_value) (x : E .t_prim)
    (ok : Safe (F.value_viewable_as_4 k s v x)) :
    (¬ holds (F.value_viewable_as_4 k s v x)) ↔ (F.value_viewable_as_4 k s v x).val = no :=
  rejected (k:="value_viewable_as") (xs:=[k.val,s.val,v.val,x.val])
    (b:=if v.val.ty != "object" then v.val == x.val else
      slot (getObj s.val v.val) "object_class_" == k.val &&
      slot (getObj s.val v.val) "object_prim_value_" == present x.val) r1017 rfl ok.2

theorem viewClean (k : E .t_string) (s : E .t_state) (v : E .t_value) (x : E .t_prim)
    (accepted : holds (F.value_viewable_as_4 k s v x)) : Safe x := by
  have clean := inputs "value_viewable_as" [k.val,s.val,v.val,x.val] (positive accepted)
  exact safe _ (first (rest (rest (rest clean))))

theorem viewDomain {a : Ty} (lift : E a → E .t_prim)
    (forward : ∀ x, Safe x → Safe (lift x)) (backward : ∀ x, Safe (lift x) → Safe x)
    (k : E .t_string) (s : E .t_state) (v : E .t_value)
    (hk : Safe k) (hs : Safe s) (hv : Safe v) :
    (∀ x, ¬ holds (F.value_viewable_as_4 k s v (lift x))) ↔
      ∀ x, Safe x → Safe (lift x) ∧ Safe (F.value_viewable_as_4 k s v (lift x)) ∧
        (F.value_viewable_as_4 k s v (lift x)).val = no := by
  constructor
  · intro h x hx
    have px := forward x hx
    have test := total_value_viewable_as_4 k s v (lift x) hk.2 hs.2 hv.2 px.2
    exact ⟨px,test,(visible _ _ _ _ test).mp (h x)⟩
  · intro h x hit
    have hx := backward x (viewClean _ _ _ _ hit)
    obtain ⟨_,test,neg⟩ := h x hx
    exact (visible _ _ _ _ test).mpr neg hit

theorem boolView (s : E .t_state) (v : E .t_value) (hs : Safe s) (hv : Safe v) :
    (∀ x : E .t_bool, ¬ holds (F.value_viewable_as_4 F.lit8 s v (F.prim_bool_1 x))) ↔
      ∀ x : E .t_bool, Safe x → Safe (F.prim_bool_1 x) ∧
        Safe (F.value_viewable_as_4 F.lit8 s v (F.prim_bool_1 x)) ∧
        (F.value_viewable_as_4 F.lit8 s v (F.prim_bool_1 x)).val = no :=
  viewDomain F.prim_bool_1 (fun x ok => total_prim_bool_1 x ok.2)
    (fun x ok => safe x (first (inputs "prim_bool" [x.val] ok.2))) _ _ _ total_lit8 hs hv

theorem numberView (s : E .t_state) (v : E .t_value) (hs : Safe s) (hv : Safe v) :
    (∀ x : E .t_number, ¬ holds (F.value_viewable_as_4 F.lit11 s v (F.prim_number_1 x))) ↔
      ∀ x : E .t_number, Safe x → Safe (F.prim_number_1 x) ∧
        Safe (F.value_viewable_as_4 F.lit11 s v (F.prim_number_1 x)) ∧
        (F.value_viewable_as_4 F.lit11 s v (F.prim_number_1 x)).val = no :=
  viewDomain F.prim_number_1 (fun x ok => total_prim_number_1 x ok.2)
    (fun x ok => safe x (first (inputs "prim_number" [x.val] ok.2))) _ _ _ total_lit11 hs hv

/-- The equality in the existential branch of red_expr_call_3 supplies
the actual clean receiver before the negated callability test. -/
theorem callGate (s : E .t_state) (v : E .t_value) (hs : Safe s) (hv : Safe v) :
    ((F.type_of_1 v ≠ F.type_object_0) ∨
      (∃ l : E .t_object_loc, v = F.value_object_1 l ∧ ¬ holds (F.is_callable_2 s l))) ↔
    ((Safe (F.type_of_1 v) ∧ Safe F.type_object_0 ∧ F.type_of_1 v ≠ F.type_object_0) ∨
      (∃ l : E .t_object_loc, v = F.value_object_1 l ∧ Safe l ∧ Safe (F.value_object_1 l) ∧
        Safe (F.is_callable_2 s l) ∧ (F.is_callable_2 s l).val = no)) := by
  constructor
  · rintro (neq|⟨l,eq,neg⟩)
    · exact .inl ⟨total_type_of_1 v hv.2,total_type_object_0,neq⟩
    · have ref : Safe (F.value_object_1 l) := eq ▸ hv
      have loc := safe l (first (inputs "value_object" [l.val] ref.2))
      have test := total_is_callable_2 s _ hs.2 ref.2
      exact .inr ⟨l,eq,loc,ref,test,(callable _ _ test).mp neg⟩
  · rintro (⟨_,_,neq⟩|⟨l,eq,_,_,ok,neg⟩)
    · exact .inl neq
    · exact .inr ⟨l,eq,(callable _ _ ok).mpr neg⟩

theorem failed {x : T} (k : String) (err : x.ok = false) :
    (op {} k [x]).ok = false := by simp [op, err, T.ok]

/-- The old inequality allowed a *failed* number conversion to pass its
test for the non-numeric branch. In the revised relation the number is
examined directly and the branch is disabled. This example concerns
the guard; it does not assert a full source execution. -/
theorem oldSingleFault :
    ∃ (v : E .t_value) (n : E .t_number),
      Safe v ∧ v.val = num (.ofInt 1) ∧ n.val.ok = false ∧
      (F.value_prim_1 (F.prim_number_1 n)).val.ok = false ∧
      v ≠ F.value_prim_1 (F.prim_number_1 n) ∧ Execution.Guard.singleItem v.val = false := by
  obtain ⟨_,w,_,bad,_⟩ := Arguments.invalidCandidate
  let b := F.convert_value_to_boolean_1 w
  let p := F.prim_bool_1 b
  let n := F.convert_prim_to_number_1 p
  let v := F.value_prim_1 (F.prim_number_1 (F.JsNumber_of_int_1 F.sym45))
  have eq : v.val = num (.ofInt 1) := numberValue F.sym45 1 unitInt
  have ok : Safe v := safe v (by rw [eq]; simp [num,T.ok])
  have h : b.val.ok = false := failed "convert_value_to_boolean" bad
  have g : p.val.ok = false := failed "prim_bool" h
  have k : n.val.ok = false := failed "convert_prim_to_number" g
  have r : (F.prim_number_1 n).val.ok = false := failed "prim_number" k
  have t : (F.value_prim_1 (F.prim_number_1 n)).val.ok = false := failed "value_prim" r
  refine ⟨v,n,ok,eq,k,t,?_,by rw [eq]; rfl⟩
  intro e
  exact Bool.false_ne_true (t.symm.trans (e ▸ ok.2))

end JsProof.JSCert.Typed.Negatives
