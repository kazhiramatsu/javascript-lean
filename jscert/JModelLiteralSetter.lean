import JModelLiteralInstall
import Test262LiteralMethodStatic

/-!
An accessor is looked up on the actual home object, preserving the
receiver and passing exactly one undefined argument. The VM body
supplies the method execution used in ordinary Set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear AsyncMachine
open Objects (ObjectId)
open GeneratorMeta (key)

def discard {A : Type} (p : Task A) : Task Unit := p.bind fun _ => .done ()

def update (home : ObjectId) : Task Unit :=
  .read fun h => fetch (Objects.search h home (key "accessor") (h.nodes.length+1)) fun
  | some hit =>
    match hit.descriptor with
    | .accessor _ (some f) .. => discard (call f (.explicit home) [.undef] false)
    | _ => .blocked "missing setter"
  | none => .blocked "absent accessor"

theorem update_eq (home : ObjectId) (h : Store) :
    effect (update home) h = (setter h home).map (Prod.mk ()) := by
  rw [update,effect,Flow.Linear.lookup,setter]
  cases Objects.search h home (key "accessor") (h.nodes.length+1) with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some hit =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases hit.descriptor with
      | data => rfl
      | accessor _ set =>
        cases set with
        | none => rfl
        | some f =>
          dsimp only
          rw [discard,sequence,call_eq]
          cases LiteralMethod.call h f (.explicit home) [.undef] false with
          | none => rfl
          | some pair => cases pair; rfl

theorem setter_call {h t : Store} {home : ObjectId} (ok : Ends (update home) h () t) :
    ∃ hit getter f e c v, Objects.Search h home (key "accessor") (h.nodes.length+1) (some hit) ∧
      hit.descriptor = .accessor getter (some f) e c ∧
      Ends (call f (.explicit home) [.undef] false) h v t ∧
      ∀ hooks : Objects.Calls Memory, hooks f (.object home) [.undef] h = (.normal v,t) →
      Objects.Set hooks h home (key "accessor") .undef (.object home)
        (h.nodes.length+1) (.normal true,t) := by
  rw [relation,runs_iff,update_eq] at ok
  cases eq : setter h home <;> rw [eq] at ok <;> cases ok
  obtain ⟨hit,g,f,e,c,v,s,d,ran,actual⟩ := setter_effect eq
  exact ⟨hit,g,f,e,c,v,s,d,call_iff.mpr ran,actual⟩

def reference (home : ObjectId) (k : LiteralMethod.Kind) : Task Unit :=
  (install home k k.key true 0 .reference).bind fun id =>
    if k == .setter then update home
    else discard (call id (.explicit home) [] (k == .generator))

theorem reference_eq (home : ObjectId) (k : LiteralMethod.Kind) (h : Store) :
    effect (reference home k) h = (LiteralMethod.reference h home k).map (Prod.mk ()) := by
  rw [reference,sequence,install_eq,LiteralMethod.reference]
  cases once h home k k.key true 0 .reference with
  | none => rfl
  | some pair =>
    obtain ⟨id,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases k == .setter with
    | true => exact update_eq _ _
    | false =>
      rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true)]
      rw [discard,sequence,call_eq]
      cases LiteralMethod.call t id (.explicit home) [] (k == .generator) with
      | none => rfl
      | some pair => cases pair; rfl

end JsProof.JSCert.Registered.LiteralPlan
