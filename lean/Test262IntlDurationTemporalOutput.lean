import ObjectIntlDurationPartTriples
import Test262IntlDurationTemporalBatch

/-!
Keep locale selection arbitrary. Use the same resolved formatter and deterministic lower number and list data on both calls. Strings are concatenated. Parts are fresh ordinary arrays whose length, type, value, and unit reads use the exact source assertion schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open Intl.Duration Intl.Duration.Render
open IntlDurationPattern (target heap direct)
open IntlDurationStyles (Success object)
open IntlBrand (r)
open IntlUnboundMethods (ops installed)

structure Entered (parts : Bool) : Prop where
  origin : Intl.instanceAt ops (fun _ => r.holder) r.ctor (target parts).frame =
    some (.normal 11,heap parts)
  called : ∀ call, Get call (heap parts) 11 (GeneratorMeta.key (target parts).name)
    (.object 11) 2 (.normal (.object r.function),heap parts)
  branded : ∀ (x : Objects.Value) A (k : Intl.Entry.After Unit A),
    Intl.enter (target parts).slots (target parts).service.name (.object 11) [x] (heap parts) k =
      k 11 [x] (heap parts)
  options : ∀ two, ∃ s, Success .omitted none two s

def resolves (two : Bool) :=
  match Styles.resolve (object none) two with
  | some ⟨_,.ok _⟩ => true
  | _ => false

theorem entered (parts : Bool) : Entered parts := by
  have before := IntlDurationReject.stable (target parts)
  refine ⟨?_,fun _ => ⟨_,.parent before.receiver rfl rfl
    (.own before.parent (Object.own_put _ _ _)),.data⟩,
    fun _ _ k => Intl.accepts ((installed _).branded IntlBrand.empty) k,?_⟩
  · cases parts <;> rfl
  · intro two
    have done : resolves two = true := by cases two <;> kernel_rfl
    unfold resolves at done
    cases eq : Styles.resolve (object none) two with
    | none => rw [eq] at done;cases done
    | some a =>
      obtain ⟨ks,result⟩ := a
      rw [eq] at done
      cases result with
      | error => cases done
      | ok s => exact ⟨s,IntlDurationStyles.success .omitted eq rfl⟩

def reports (e : Environment) (sep : Separators) (s : Styles.Slots) (d : Record) :=
  Spec.parts e (Spec.build sep s d)

structure SameOutput (parts : Bool) (a b : Record) : Prop where
  plans : ∀ sep s, Spec.build sep s a = Spec.build sep s b
  expansion : ∀ e sep s, Consumed (buckets e (Spec.build sep s a)) (list e (Spec.build sep s a))
    (reports e sep s a)
  string : parts = false → ∀ e sep s,
    Identity.same (.primitive (.text (render (reports e sep s a))))
      (.primitive (.text (render (reports e sep s b)))) = true
  arrays : parts = true → ∀ e sep s,
    Capacity.Sized e (Spec.build sep s a) →
    ∀ h : Heap Unit, h.node 0 = some {} →
      Rows.FieldsCompared h (reports e sep s a) (reports e sep s b)

theorem identical (parts : Bool) {a b} (eq : a = b) : SameOutput parts a b := by
  cases eq
  refine ⟨fun _ _ => rfl,fun e _ _ => (expansion e _).1,fun _ _ _ _ =>
    (Identity.same_iff ..).mpr rfl,?_⟩
  intro _ e sep s lower h root
  exact Rows.allFields rfl root (Capacity.limit (s:=s) (seps:=sep) (d:=a) rfl lower)

end JsProof.Test262.IntlDurationTemporal
