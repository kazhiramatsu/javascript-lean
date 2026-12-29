import ObjectDefineOwn

/-! Project repeated ordinary DefineOwnProperty operations to one key.
Only the current descriptor and extensibility influence validation.
A successful trajectory lifts to every concrete object with that
projection, preserving the prototype and all other own descriptors. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.SlotProjection
open Properties

def run (extensible : Bool) : Option Descriptor → List Fields → Option (Option Descriptor)
  | old,[] => some old
  | old,d::ds => do
    let current ← validate extensible old d
    run extensible (some current) ds

inductive Writes (k : Key) : Object → List Fields → Object → Prop where
  | nil : Writes k o [] o
  | cons : Applied o k d t → Writes k t ds u → Writes k o (d::ds) u

theorem Writes.frame {k o ds u} (steps : Writes k o ds u) :
    u.prototype = o.prototype ∧ u.extensible = o.extensible ∧
      ∀ j, j ≠ k → u.own j = o.own j := by
  induction steps with
  | nil => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | cons first _ ih =>
    obtain ⟨proto,ext,rest⟩ := first.frame
    exact ⟨ih.1.trans proto,ih.2.1.trans ext,fun j ne =>
      (ih.2.2 j ne).trans (rest j ne)⟩

theorem Writes.unique {k o ds u t} (a : Writes k o ds u) (b : Writes k o ds t) : u = t := by
  induction a with
  | nil => cases b;rfl
  | cons first _ ih =>
    cases b with
    | cons other more =>
      cases first.unique other
      exact ih more

theorem run_iff {o : Object} {k : Key} {ds answer} :
    run o.extensible (o.own k) ds = some answer ↔
      ∃ t, Writes k o ds t ∧ t.own k = answer := by
  induction ds generalizing o with
  | nil =>
    constructor
    · intro ok;exact ⟨o,.nil,Option.some.inj ok⟩
    · rintro ⟨t,done,seen⟩
      cases done
      rw [run,seen]
  | cons d ds ih =>
    rw [run]
    constructor
    · intro ok
      cases valid : validate o.extensible (o.own k) d with
      | none => rw [valid] at ok;cases ok
      | some next =>
        rw [valid] at ok
        have done : run o.extensible (some next) ds = some answer := ok
        have entry : Applied o k d (install o k next) :=
          ⟨next,validate_iff.mp valid,rfl⟩
        rw [← entry.frame.2.1,← install_own o k next] at done
        obtain ⟨t,more,seen⟩ := ih.mp done
        exact ⟨t,.cons entry more,seen⟩
    · rintro ⟨t,steps,seen⟩
      cases steps with
      | cons first rest =>
        obtain ⟨next,valid,installed⟩ := first.result
        have done := ih.mpr ⟨t,rest,seen⟩
        rw [first.frame.2.1,installed] at done
        rw [validate_iff.mpr valid]
        exact done

theorem fresh_iff {k : Key} {ds answer} :
    run true none ds = some answer ↔
      ∀ o : Object, o.extensible = true → o.own k = none →
        ∃ t, Writes k o ds t ∧ t.own k = answer := by
  constructor
  · intro ok o extensible absent
    apply run_iff.mp
    rw [extensible,absent]
    exact ok
  · intro holds
    exact run_iff.mpr (holds {} rfl rfl)

end JsProof.Objects.SlotProjection
