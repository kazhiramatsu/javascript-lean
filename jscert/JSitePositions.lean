import JSiteGate

/-!
Every bound in the dispatch table is checked at the signature of its
stored node. The empty arity case is separate. Domain inversion is used
only for actual nodes; computed results do not inherit operand types.
-/
namespace JsProof.JSCert.Typed.OutSelection
open Concrete Total Invariant SiteModel
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option Elab.async false
set_option backward.match.sparseCases false

def channel : Ty → Bool
  | .t_prog | .t_ext_prog | .t_stat | .t_ext_stat | .t_expr | .t_ext_expr | .request _ => true
  | _ => false

def plan (k : String) := outPositions.find? (fun p => p.1 == k)

def accepts (ts : List Ty) (i : Nat) : Bool → Bool
  | false => (ts[i]? matches some .t_out)
  | true => (ts[i]? matches some (.reply _))

def check (p : String × Nat × Bool) : Bool :=
  match expected p.1 1 .t_expr with
  | none => true
  | some ts => accepts ts p.2.1 p.2.2

theorem table : outPositions.all check = true := by decide +kernel

/-- Four rows in JsPrettyInterm.v (1226, 1233, 1408, 1413) have no
corresponding nonempty domain in the port. This is a statement about
the signatures used by the 938 rules, not about all Coq configurations. -/
theorem unmatched :
    outPositions.length = 303 ∧
    ((outPositions.filter fun row => (expected row.1 1 .t_expr).isNone).map Prod.fst) =
      ["spec_init_throw_type_error_1","spec_new_object_1","spec_call_bool_proto_to_string_1",
       "spec_call_number_proto_to_string_2"] := by decide +kernel

def catchesWidth (k : String) : Nat :=
  if k = "stat_label_1" ∨ k = "stat_while_3" ∨ k = "stat_do_while_2" then 1
  else if k = "stat_try_1" ∨ k = "stat_switch_2" then 2 else 0

variable {k : String} {ts : List Ty} {a : Ty} {i : Nat} {b : Bool} {l : String}

theorem empty (sig : Signature k [] a) (visible : channel a = true) :
    plan k = none ∧ catchesWidth k = 0 := by
  cases sig <;> rename_i group <;> cases group <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem reads (shape : NodeShape k ts a) (visible : channel a = true) (pos : ts ≠ []) :
    expected k 1 .t_expr = some ts := by
  have read := shape.read
  have n : ts.length ≠ 0 := by simpa using pos
  unfold expected at read ⊢
  rw [ite_eq_right n] at read
  cases a <;> first | exact read | contradiction

theorem available (sig : Signature k ts a)
    (node : route k ts.length = some (k,ts.length,"node")) (visible : channel a = true)
    (hit : plan k = some (l,i,b)) : expected k 1 .t_expr = some ts := by
  apply reads (checked sig node) visible
  rintro rfl
  rw [(empty sig visible).1] at hit
  contradiction

theorem selected (sig : Signature k ts a)
    (node : route k ts.length = some (k,ts.length,"node")) (visible : channel a = true)
    (hit : plan k = some (l,i,b)) : accepts ts i b = true := by
  have domain := available sig node visible hit
  have valid := List.all_eq_true.mp table (l,i,b) (List.mem_of_find?_eq_some hit)
  have selected := List.find?_some hit
  have eq : l = k := eq_of_beq selected
  subst l
  unfold check at valid
  rw [show (k,i,b).1 = k from rfl, domain] at valid
  exact valid

private def checkWidth (k : String) : Bool :=
  match expected k 1 .t_expr with
  | some ts => decide (catchesWidth k ≤ ts.length)
  | _ => true

theorem wide (sig : Signature k ts a)
    (node : route k ts.length = some (k,ts.length,"node")) (visible : channel a = true) :
    catchesWidth k ≤ ts.length := by
  by_cases h : ts = []
  · subst ts; rw [(empty sig visible).2]; exact Nat.zero_le _
  suffices ok : checkWidth k = true by
    rw [checkWidth,reads (checked sig node) visible h] at ok
    exact of_decide_eq_true ok
  have casesWidth : catchesWidth k = 0 ∨ k = "stat_label_1" ∨ k = "stat_while_3" ∨
      k = "stat_do_while_2" ∨ k = "stat_try_1" ∨ k = "stat_switch_2" := by
    unfold catchesWidth
    split
    · rename_i found
      rcases found with a|b|c
      · exact .inr (.inl a)
      · exact .inr (.inr (.inl b))
      · exact .inr (.inr (.inr (.inl c)))
    · split
      · exact .inr (.inr (.inr (.inr (by assumption))))
      · exact .inl rfl
  rcases casesWidth with zero|rfl|rfl|rfl|rfl|rfl
  · simp [checkWidth,reads (checked sig node) visible h,zero]
  all_goals exact rfl

theorem direct (h : accepts ts i false = true) : ts[i]? = some .t_out := by
  rw [accepts] at h
  split at h <;> first | assumption | contradiction

theorem wrapped (h : accepts ts i true = true) : ∃ t, ts[i]? = some (.reply t) := by
  rw [accepts] at h
  split at h
  · exact ⟨_,by assumption⟩
  · contradiction

end JsProof.JSCert.Typed.OutSelection
