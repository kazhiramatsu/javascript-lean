import Test262AssignmentGlobalWrite

/-!
Object.getOwnPropertyDescriptor allocates a fresh object. Bind that
result to desc, read it back and compare the four ordinary fields.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentGlobal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global initial scope ctx binding)
open Objects.Compound.Env (Record Resolves resolve_iff)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)

def descriptor (name : String) (h : World) :=
  IntrinsicOwn.getOwnDescriptor h global ObjectBox.Brand.ordinary.prototype (key name)

def capture (name : String) := binding false "desc" (descriptor name)

def Fields.seen (h : World) (id : ObjectId) (f : Fields) :=
  decide (ObjectBox.read h id (key "value") = some f.value) &&
  decide (ObjectBox.read h id (key "writable") = some f.writable) &&
  decide (ObjectBox.read h id (key "enumerable") = some f.enumerable) &&
  decide (ObjectBox.read h id (key "configurable") = some f.configurable)

def Program.finish (h : World) (p : Program) : Option World := do
  match p.observe with
  | none => return h
  | some fields =>
    let (.normal (.object id),t) ← Objects.Assignment.run (capture p.name) h | none
    guard (decide (ObjectBox.read t global (key "desc") = some (.object id)))
    guard (fields.seen t id)
    return t

def Program.Observed (h t : World) (p : Program) : Prop :=
  match p.observe with
  | none => t = h
  | some fields =>
    ∃ id, Objects.Assignment.Executes (capture p.name) h (.normal (.object id),t) ∧
      ObjectBox.read t global (key "desc") = some (.object id) ∧ fields.seen t id = true

variable {p : Program} {h t u : World} {fields : Fields} {id : ObjectId}

theorem observe_iff : p.finish h = some t ↔ p.Observed h t := by
  unfold Program.finish Program.Observed
  cases p.observe with
  | none => exact ⟨fun ok => (Option.some.inj ok).symm,fun eq => congrArg some eq.symm⟩
  | some f =>
    constructor
    · intro ok
      obtain ⟨⟨status,_⟩,ran,more⟩ := unpack ok
      cases status <;> try cases more
      rename_i result
      cases result <;> try cases more
      obtain ⟨_,bound,more⟩ := unpack more
      obtain ⟨_,seen,done⟩ := unpack more
      cases done
      exact ⟨_,Objects.Assignment.run_iff.mp ran,of_decide_eq_true (guarded bound),guarded seen⟩
    · rintro ⟨_,ran,bound,seen⟩
      refine repack (Objects.Assignment.run_iff.mpr ran) (repack (require_eq bound)
        (repack (x := ()) ?_ rfl))
      rw [seen];rfl

theorem created_descriptor (written : p.Written h t) :
    ∃ id u, descriptor p.name t = some (.normal (.object id),u) ∧
      IntrinsicOwn.Fresh t u ObjectBox.Brand.ordinary.prototype id p.slot ∧ id ≠ global := by
  obtain ⟨_,node,slot⟩ := written.own
  obtain ⟨_,_,call,fresh⟩ := IntrinsicOwn.returned node slot ObjectBox.Brand.ordinary.prototype
  exact ⟨_,_,call,fresh,fresh.distinct node⟩

theorem field_values (ok : fields.seen h id = true) :
    ObjectBox.read h id (key "value") = some fields.value ∧
    ObjectBox.read h id (key "writable") = some fields.writable ∧
    ObjectBox.read h id (key "enumerable") = some fields.enumerable ∧
    ObjectBox.read h id (key "configurable") = some fields.configurable := by
  rw [Fields.seen,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1.1.1,of_decide_eq_true ok.1.1.2,
    of_decide_eq_true ok.1.2,of_decide_eq_true ok.2⟩
end JsProof.Test262.AssignmentGlobal
