import JSiteSelection

/-!
Accepted equality excludes both internal failures *without* a shape
hypothesis. A rejected raw read has a different fault key from a rejected
Some constructor. With a valid input we also know the read itself succeeds,
and the selected record satisfies the heap condition on the outcome.
-/
namespace JsProof.JSCert.Typed.OutSelection
open Concrete Total Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem foundForm (t : T) : outAt t = absent ∨ ∃ o, outAt t = present o := by
  unfold outAt
  split
  · exact .inl rfl
  · split
    · exact .inr ⟨_,rfl⟩
    · dsimp only
      split
      · exact .inr ⟨_,rfl⟩
      · exact .inl rfl

theorem outputRead {k : String} (x : T)
    (rt : route k 1 = some (k,1,"compute"))
    (run : compute {} k [x] = some (outAt x)) :
    op {} k [x] = if x.ok then outAt x else .fault k := by
  unfold route at rt
  cases c : x.ok <;> simp [op,c,rt,run]

theorem outputSome (o : T) :
    op {} "Some" [o] = if o.ok then present o else .fault "Some" := by
  have rt := r70
  unfold route at rt
  cases c : o.ok <;> simp [op,c,rt,present]

theorem equality {k : String} {x o : T}
    (rt : route k 1 = some (k,1,"compute"))
    (run : compute {} k [x] = some (outAt x))
    (distinct : k ≠ "Some")
    (eq : op {} k [x] = op {} "Some" [o]) :
    x.ok = true ∧ o.ok = true ∧ outAt x = present o := by
  rw [outputRead x rt run, outputSome] at eq
  cases clean : x.ok <;> cases payload : o.ok <;> simp [clean,payload,present,distinct] at eq
  · rcases foundForm x with r|⟨v,r⟩
    · rw [r] at eq; contradiction
    · rw [r] at eq; contradiction
  · exact ⟨rfl,rfl,eq⟩

theorem expr (x : E .t_ext_expr) (o : E .t_out) (eq : F.out_of_ext_expr_1 x = F.Some_1 o) :
    x.val.ok = true ∧ o.val.ok = true ∧ outAt x.val = present o.val :=
  equality r375 rfl (by decide) (congrArg Subtype.val eq)

theorem prog (x : E .t_ext_prog) (o : E .t_out) (eq : F.out_of_ext_prog_1 x = F.Some_1 o) :
    x.val.ok = true ∧ o.val.ok = true ∧ outAt x.val = present o.val :=
  equality r376 rfl (by decide) (congrArg Subtype.val eq)

theorem stat (x : E .t_ext_stat) (o : E .t_out) (eq : F.out_of_ext_stat_1 x = F.Some_1 o) :
    x.val.ok = true ∧ o.val.ok = true ∧ outAt x.val = present o.val :=
  equality r378 rfl (by decide) (congrArg Subtype.val eq)

theorem spec {a : Ty} (x : E (.request a)) (o : E .t_out)
    (eq : F.out_of_ext_spec_1 x = F.Some_1 o) :
    x.val.ok = true ∧ o.val.ok = true ∧ outAt x.val = present o.val :=
  equality r377 rfl (by decide) (congrArg Subtype.val eq)

theorem tokenClean (token : {t : T // sortOK "Type" t = true}) :
    token.val.ok = true := by
  obtain ⟨t,h⟩ := token
  change t.ok = true
  cases status : t.ok with
  | true => rfl
  | false => simp [sortOK,status] at h

theorem erased {a : Ty} (token : {t : T // sortOK "Type" t = true}) (o : E .t_out)
    (h : o.val.ok = true) :
    op {} "@specret_out" [token,o.val] = (abnormal a o).val ∧ Safe (abnormal a o) :=
  total_abnormal a token (tokenClean token) o h

theorem unchecked :
    let token := T.fault "bad token"
    let div : E .t_out := ⟨atom "out_div",.diverge⟩
    op {} "@specret_out" [token,div.val] ≠ (abnormal .t_value div).val := by
  simp [op,abnormal,T.ok]

end JsProof.JSCert.Typed.OutSelection
