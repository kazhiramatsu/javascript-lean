import JSiteBase

/-!
The historical compiler prints nat at three signed length binders.
The corresponding equality in JTyped and JExecution recovers the exact
natural, assuming a defined length result. Equality to a negative integer
is impossible even without that assumption. The list theorem concerns the
length of the represented sequence. The string theorem concerns code units.
-/
namespace JsProof.JSCert.Source.Width
open Concrete Typed Typed.Total
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem list_guard {a : Ty} (xs : E (.seq a)) (n : E .t_int) :
    n = F.length_1 xs ∧ n.val.ok = true ↔
      xs.val.ok = true ∧ n.val = .z xs.val.args.length := by
  constructor
  · rintro ⟨rfl,ok⟩
    have good : xs.val.ok = true :=
      Site.first (Site.inputs "length" [xs.val] ok)
    exact ⟨good,Site.lengthInt xs good⟩
  · rintro ⟨ok,eq⟩
    refine ⟨Subtype.ext (eq.trans (Site.lengthInt xs ok).symm),?_⟩
    simp [eq,T.ok]

private theorem length_raw (x : T) (ok : x.ok = true) :
    op {} "String.length" [x] =
      (compute {} "String.length" [x]).getD (.fault "String.length") := by
  have r := r72
  unfold route at r
  simp [op,ok,r]

private theorem string_shape (x : T) (ok : x.ok = true)
    (h : (op {} "String.length" [x]).ok = true) :
    ∃ xs, x = units xs ∧ op {} "String.length" [x] = .z xs.length := by
  rw [length_raw x ok] at h ⊢
  cases x with
  | val v =>
    cases v with
    | primitive d =>
      cases d with
      | text xs => exact ⟨xs,rfl,rfl⟩
      | _ => change (T.fault "String.length").ok = true at h; simp [T.ok] at h
    | _ => change (T.fault "String.length").ok = true at h; simp [T.ok] at h
  | _ => change (T.fault "String.length").ok = true at h; simp [T.ok] at h

theorem string_guard (s : E .t_string) (n : E .t_int) :
    n = F.String_length_1 s ∧ n.val.ok = true ↔
      ∃ xs, s.val = units xs ∧ n.val = .z xs.length := by
  constructor
  · rintro ⟨rfl,ok⟩
    exact string_shape s.val (Site.first (Site.inputs "String.length" [s.val] ok)) ok
  · rintro ⟨xs,text,eq⟩
    refine ⟨Subtype.ext (eq.trans ?_),?_⟩
    · change _ = op {} "String.length" [s.val]
      rw [text,length_raw _ (by simp [units,T.ok])]; rfl
    · simp [eq,T.ok]

theorem elision_length (es : E (.seq (.opt .t_expr))) (n : E .t_int)
    (eq : n = F.length_1 es) {z : Int} (integer : n.val = .z z) :
    z = Int.ofNat es.val.args.length ∧ 0 ≤ z := by
  have ok : n.val.ok = true := by simp [integer,T.ok]
  have same := ((list_guard es n).mp ⟨eq,ok⟩).2
  cases T.z.inj (integer.symm.trans same)
  exact ⟨rfl,Int.natCast_nonneg _⟩

theorem string_length (s : E .t_string) (n : E .t_int)
    (eq : n = F.String_length_1 s) {z : Int} (integer : n.val = .z z) :
    (∃ xs, s.val = units xs ∧ z = Int.ofNat xs.length) ∧ 0 ≤ z := by
  have ok : n.val.ok = true := by simp [integer,T.ok]
  obtain ⟨xs,text,same⟩ := (string_guard s n).mp ⟨eq,ok⟩
  cases T.z.inj (integer.symm.trans same)
  exact ⟨⟨xs,text,rfl⟩,Int.natCast_nonneg _⟩

end JsProof.JSCert.Source.Width
