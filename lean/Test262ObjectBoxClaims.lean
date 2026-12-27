import Test262ObjectBox

/-!
Observable consequences of the generic constructor semantics. A fresh
wrapper stores the uncoerced primitive. TypeError in the admitted
valueOf calls is possible precisely for undefined and null.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {h t : World} {v x : V} {mode : Boxing.Mode} {i : ObjectId}

theorem Applied.alias (ok : Applied h mode (.object i) x t) (standard : Boxing.Standard mode) :
    x = .object i ∧ h.nodes = t.nodes ∧ t.extra.locals = h.extra.locals := by
  obtain ⟨j,rfl,r,exec,result,rfl⟩ := ok
  have ran := Boxing.run_iff.mpr exec
  cases mode with
  | derived _ => cases standard
  | _ => cases ran; cases result; exact ⟨rfl,rfl,rfl⟩

theorem Applied.stored (ok : Applied h mode v x t) (standard : Boxing.Standard mode)
    (supported : Boxing.Boxable v) :
    ∃ id o, x = .object id ∧ Assign.wrapper realm.wrapperPrototype v = some o ∧
      Boxing.New h o id t ∧ wrapped t id = some v := by
  obtain ⟨j,rfl,r,exec,result,rfl⟩ := ok
  obtain ⟨idObject,id,u,shape,ran,made,saved⟩ := Boxing.wrapped realm h supported standard
  have eq := Option.some.inj ((Boxing.run_iff.mpr exec).symm.trans ran)
  subst r
  cases result
  refine ⟨j,idObject,rfl,shape,⟨made.id,made.fresh,made.shape,made.kept⟩,?_⟩
  change (u.extra.wrappers.find? fun p => p.1 == j).map Prod.snd = _
  rw [saved]
  change (((j,v)::h.extra.wrappers).find? fun p => p.1 == j).map Prod.snd = _
  rw [List.find?_cons]
  dsimp only
  have same : (j == j) = true := decide_eq_true (rfl : j = j)
  rw [same]
  rfl

theorem Applied.blank (ok : Applied h mode v x t)
    (direct : mode = .call ∨ mode = .construct)
    (isNull : v = .undef ∨ v = .primitive .null) :
    x = .object h.nodes.length ∧
      Boxing.New h (Boxing.blank Brand.ordinary.prototype) h.nodes.length t := by
  obtain ⟨j,rfl,r,exec,result,rfl⟩ := ok
  have ran := Boxing.run_iff.mpr exec
  have eq : r = Boxing.allocated h realm.objectPrototype := by
    apply Option.some.inj
    rcases direct with rfl | rfl
    · exact ran.symm.trans (Boxing.nullish realm h isNull).1
    · exact ran.symm.trans (Boxing.nullish realm h isNull).2.1
  subst r
  cases result
  have fresh := (Boxing.allocated_new h realm.objectPrototype).1
  exact ⟨rfl,⟨fresh.id,fresh.fresh,fresh.shape,fresh.kept⟩⟩

theorem converted_domain {r} (ran : Boxing.run realm h .valueOf v = some r) :
    Boxing.InDomain v := by
  cases v with
  | object i => exact .inr (.inr ⟨i,rfl⟩)
  | symbol i => exact .inl True.intro
  | primitive d =>
    cases d with
    | null => exact .inr (.inl (.inr rfl))
    | undef => exact .inr (.inl (.inl rfl))
    | text units =>
      by_cases ok : units.length ≤ 4294967295 ∧ units.all (fun u => u < 65536) = true
      · exact .inl ok
      have invalid : realm.ops.box h (.primitive (.text units)) = none := by
        change Assign.freshBox _ _ _ _ = _
        rw [Assign.freshBox,Assign.wrapper,ite_eq_right ok]
        rfl
      change (Assign.ask (.box (.primitive (.text units)))).run realm.ops h = some r at ran
      rw [Assign.ask,Assign.Plan.run,Assign.Request.invoke,invalid] at ran
      cases ran
    | _ => exact .inl True.intro

theorem Converted.failed (ok : Converted h .valueOf v .typeError t) :
    (v = .undef ∨ v = .primitive .null) ∧
    t = record h (.convert .valueOf v .typeError) := by
  obtain ⟨r,exec,result,rfl⟩ := ok
  have ran := Boxing.run_iff.mpr exec
  have bad := ((Boxing.error_iff (converted_domain ran) ran).mp result).2
  rw [(Boxing.nullish realm h bad).2.2] at ran
  cases ran
  exact ⟨bad,rfl⟩

theorem Step.caught {e} (ok : Step h (.throws e) t) :
    ∃ v u, Evaluates h e v u ∧ (v = .undef ∨ v = .primitive .null) ∧
      t = record (record u (.convert .valueOf v .typeError)) .caught := by
  obtain ⟨v,u,s,arg,conversion,rfl⟩ := ok
  obtain ⟨isNull,rfl⟩ := conversion.failed
  exact ⟨v,u,arg,isNull,rfl⟩
end JsProof.Test262.ObjectBox
