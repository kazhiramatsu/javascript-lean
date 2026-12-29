import ObjectBufferDispatch
import Test262Assert

/-!
Each unique binding is exercised completely before moving to the next.
No two groups alias. The terminal buffer slots stay in source order. A requested
post-detachment observation forces an actual transition between the two reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlots
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers


structure Group where
  binding : String
  access : Accessor
  size : Nat
  maximum : Option Nat
  before : Option Datum
  after : Option Datum
  deriving Lean.ToExpr, DecidableEq, Repr

def Group.probes (g : Group) :=
  (if g.before.isSome then 1 else 0) + (if g.after.isSome then 1 else 0)

def Group.creates (g : Group) := Slots.create g.access.shared g.size g.maximum

def query (k : Accessor) (b : Slots) : Option Datum → Bool
  | none => true
  | some expected =>
    match Buffers.lookup k (realm k (some b) true) 4 with
    | some (.normal (.primitive v),_) => Harness.same v expected
    | _ => false

def Observes (k : Accessor) (b : Slots) : Option Datum → Prop
  | none => True
  | some expected =>
    let h := realm k (some b) true
    Get (dispatch k) h 4 k.key (.object 4) 2 (.normal (.primitive expected),h)

theorem query_iff {k b d} : query k b d = true ↔ Observes k b d := by
  cases d with
  | none => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | some d =>
    change query k b (some d) = true ↔ Get _ _ _ _ _ _ _
    rw [get_iff]
    change _ ↔ Buffers.lookup k (realm k (some b) true) 4 = _
    rw [query,read_inherited]
    cases inspect k (some b) with
    | normal x =>
      cases x with
      | primitive v => exact (Harness.same_iff v d).trans (by simp)
      | _ => simp
    | _ => simp

def transition (b : Slots) : Option Datum → Option Slots
  | none => some b
  | some _ => b.detach

def exercise (g : Group) : Option Slots :=
  match g.creates with
  | none => none
  | some b =>
    if query g.access b g.before then
      match transition b g.after with
      | none => none
      | some t => if query g.access t g.after then some t else none
    else none

def Exercised (g : Group) (t : Slots) : Prop :=
  ∃ b, g.creates = some b ∧ Observes g.access b g.before ∧
    transition b g.after = some t ∧ Observes g.access t g.after

theorem exercise_iff {g t} : exercise g = some t ↔ Exercised g t := by
  constructor
  · intro h
    rw [exercise] at h
    split at h
    · cases h
    next b made =>
      split at h
      next obs =>
        split at h
        · cases h
        next out step =>
          split at h
          next last =>
            cases h
            exact ⟨b,made,query_iff.mp obs,step,query_iff.mp last⟩
          · cases h
      · cases h
  · rintro ⟨b,made,obs,step,last⟩
    simp only [exercise,made,query_iff.mpr obs,step,query_iff.mpr last,ite_true]

theorem Exercised.after {g t d} (h : Exercised g t) (checked : g.after = some d) :
    ∃ b, g.creates = some b ∧ b.Valid ∧ b.detach = some t ∧ t.limit = b.limit ∧
      t.size = 0 ∧ t.ceiling = 0 ∧ b.isShared = false ∧
      inspect g.access (some t) = .normal (.primitive d) := by
  obtain ⟨b,made,_,step,last⟩ := h
  rw [checked] at step last
  have moved : b.detach = some t := step
  have eq := after_detach moved
  refine ⟨b,made,(created made).1,moved,eq.1,eq.2.1,eq.2.2.1,?_,?_⟩
  · obtain ⟨n,m,rfl,_⟩ := detached_iff.mp moved; rfl
  · have observed := get_iff.mp (show Get (dispatch g.access) _ 4 g.access.key _ 2 _ from last)
    change Buffers.lookup g.access (realm g.access (some t) true) 4 = _ at observed
    rw [read_inherited] at observed
    exact (Prod.mk.inj (Option.some.inj observed)).1

def batch : List Group → Option (List Slots)
  | [] => some []
  | g :: gs => do
    let t ← exercise g
    let ts ← batch gs
    return t :: ts

inductive Checked : List Group → List Slots → Prop
  | nil : Checked [] []
  | cons : Exercised g t → Checked gs ts → Checked (g :: gs) (t :: ts)

theorem Checked.finished (h : Checked gs ts) : batch gs = some ts := by
  induction h with
  | nil => rfl
  | cons step _ ih => rw [batch,exercise_iff.mpr step,ih]; rfl

theorem batch_iff {gs ts} : batch gs = some ts ↔ Checked gs ts := by
  refine ⟨?_,Checked.finished⟩
  induction gs generalizing ts with
  | nil => intro h; cases h; exact .nil
  | cons g gs ih =>
    rw [batch]
    cases first : exercise g with
    | none => intro h; cases h
    | some t =>
      cases rest : batch gs with
      | none => intro h; cases h
      | some us =>
        intro h; cases h
        exact .cons (exercise_iff.mp first) (ih rest)

end JsProof.Test262.BufferSlots
