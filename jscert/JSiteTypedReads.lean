import JSiteTypedRecord

/-!
Safe reads from successful program and function constructors. These are
width facts about stored fields. A nested function body is a program, so
its strictness field is present. The variable collector can reach only
textual names, even after repeated strictness annotation.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem Program.width {p} (h : Program p) : p.args.length = 2 := by
  cases h
  rfl

theorem Body.width {b} (h : Body b) : b.args.length = 2 := by
  cases h
  rfl

theorem Body.nested {b} (h : Body b) : (b.atN 0).args.length = 2 := by
  cases h with
  | body _ _ tree => exact tree.width

theorem Declaration.width {d} (h : Declaration d) : d.args.length = 3 := by
  cases h
  rfl

theorem readStrict (p : E .t_prog) (ok : p.val.ok = true) :
    Safe (F.prog_intro_strictness_1 p) :=
  total_prog_intro_strictness_1 p ok (by rw [Program.width (typed p.property ok)]; decide)

theorem readFunctions (p : E .t_prog) (ok : p.val.ok = true) :
    Safe (F.prog_funcdecl_1 p) :=
  total_prog_funcdecl_1 p ok (by rw [Program.width (typed p.property ok)]; decide)

theorem readProgram (b : E .t_funcbody) (ok : b.val.ok = true) :
    Safe (F.funcbody_prog_1 b) :=
  total_funcbody_prog_1 b ok (by rw [Body.width (typed b.property ok)]; decide)

theorem readBodyStrict (b : E .t_funcbody) (ok : b.val.ok = true) :
    Safe (F.funcbody_is_strict_1 b) :=
  total_funcbody_is_strict_1 b ok (by rw [Body.nested (typed b.property ok)]; decide)
    (by rw [Body.width (typed b.property ok)]; decide)

theorem readName (d : E .t_funcdecl) (ok : d.val.ok = true) :
    Safe (F.funcdecl_name_1 d) :=
  total_funcdecl_name_1 d ok (by rw [Declaration.width (typed d.property ok)]; decide)

theorem readParams (d : E .t_funcdecl) (ok : d.val.ok = true) :
    Safe (F.funcdecl_parameters_1 d) :=
  total_funcdecl_parameters_1 d ok (by rw [Declaration.width (typed d.property ok)]; decide)

theorem readBody (d : E .t_funcdecl) (ok : d.val.ok = true) :
    Safe (F.funcdecl_body_1 d) :=
  total_funcdecl_body_1 d ok (by rw [Declaration.width (typed d.property ok)]; decide)

theorem readLiteral (x : E .t_literal) (ok : x.val.ok = true) :
    Safe (F.convert_literal_to_prim_1 x) := by
  apply total_convert_literal_to_prim_1 x ok
  intro nonNull
  rcases typed x.property ok with empty | ⟨k,d,eq,_⟩
  · exact False.elim (nonNull (by rw [empty]; rfl))
  · rw [eq]
    exact Nat.zero_lt_succ 0

theorem readVariables (x : E .t_prog) (ok : x.val.ok = true) :
    Safe (F.prog_vardecl_1 x) := by
  apply safe
  apply calcOp (k:="prog_vardecl") (xs:=[x.val]) r447 (by simp [ok])
  change (ls (collectVars x.val)).ok = true
  rw [show ls (collectVars x.val) = T.node "list" (collectVars x.val) from rfl, T.ok]
  apply List.all_eq_true.mpr
  intro v mem
  obtain ⟨u,rfl⟩ := (typed x.property ok).collect v mem
  simp [units,T.ok]

theorem readProperty (x : E .t_propname) (ok : x.val.ok = true) :
    Safe (F.string_of_propname_1 x) := by
  obtain ⟨d,eq⟩ := (typed x.property ok).2
  exact total_string_of_propname_1 x ok d eq

theorem someDefault {a : Ty} (trackedArg : tracked a = true) (d : E a) (x : E (.opt a))
    (hd : d.val.ok = true) (hx : x.val.ok = true) :
    Safe (F.unsome_default_2 d x) := by
  apply total_unsome_default_2 d x hd hx
  intro someArg
  rcases (typed x.property).1 trackedArg hx with none|⟨v,eq⟩
  · exact False.elim (someArg (by rw [none]; rfl))
  · rw [eq]
    exact Nat.zero_lt_succ 0

theorem checkAll {a : Ty} (p : E (.predicate a)) (xs : E (.seq a)) (hp : p.val.ok = true)
    (hx : xs.val.ok = true) : Safe (F.Forall_2 p xs) := by
  obtain ⟨v,eq⟩ := typed p.property hp
  exact total_Forall_2 p xs hp hx v eq

theorem appendValues (x y : E (.seq .t_value)) (hx : x.val.ok = true) (hy : y.val.ok = true) :
    Safe (F.LibList_append_2 x y) := by
  obtain ⟨xs,ex⟩ := (typed x.property).1 rfl hx
  obtain ⟨ys,ey⟩ := (typed y.property).1 rfl hy
  exact total_LibList_append_2 x y hx hy xs ex ys ey

theorem locator (x : E .t_object_loc) (hx : x.val.ok = true) :
    ∃ i, (F.value_object_1 x).val = loc i := by
  obtain ⟨i,eq⟩ := typed x.property hx
  refine ⟨i,?_⟩
  have routeOk := r1015
  unfold route at routeOk
  have eqop : op {} "value_object" [x.val] = asVal x.val := by
    have effect : compute {} "value_object" [x.val] = some (asVal x.val) := rfl
    simp [op,hx,routeOk,effect]
  change op {} "value_object" [x.val] = loc i
  rw [eqop,eq]
  rfl

theorem installAccessors (getter setter : E .t_object_loc) (e c : E .t_bool)
    (hg : getter.val.ok = true) (hs : setter.val.ok = true) (he : e.val.ok = true)
    (hc : c.val.ok = true) : Safe (F.attributes_accessor_intro_4
      (F.value_object_1 getter) (F.value_object_1 setter) e c) := by
  obtain ⟨i,eq⟩ := locator getter hg
  obtain ⟨j,same⟩ := locator setter hs
  exact total_attributes_accessor_intro_4 _ _ e c (total_value_object_1 getter hg).2
    (total_value_object_1 setter hs).2 he hc (some i) (some j)
    (by rw [eq]; rfl) (by rw [same]; rfl)

end JsProof.JSCert.Typed.Stored
