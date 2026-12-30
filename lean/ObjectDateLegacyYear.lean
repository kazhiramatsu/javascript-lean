import ObjectDateLegacyCalendar

/-! Effectful execution of the Annex B getYear and setYear protocol.
ToNumber, including its visible heap effects, is a parameter. The
first conversion result contains the integer truncation when finite. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace JsProof.Objects.Dates.LegacyYear

variable {S : Type} {w t u : World S} {i : ObjectId} {old y out : Epoch}
  {f : Coerce S} {args : List Value} {self : Value} {c : Completion Epoch}

def getter : Body S Epoch :=
  fun _ e _ w => (getYear e).map (fun v => (.normal v,w))

theorem same_heap (slot : w.internal i = some old) (ok : getYear old = some out) :
    enter w (.object i) args getter = some (.normal out,w) := by
  rw [accepted slot,getter,ok];rfl

def first (args : List Value) := args.head?.getD Value.undef

def finish (i : ObjectId) (old : Epoch) : Step S Epoch → Step S Epoch
  | some (.normal y,t) => (setYear old y).map (fun x => (.normal x,t.put i x))
  | some (.typeError,t) => some (.typeError,t)
  | some (.throwValue x,t) => some (.throwValue x,t)
  | none => none

def setter (f : Coerce S) : Body S Epoch := fun i e vs w =>
  finish i e (f (first vs) w)

inductive Action (f : Coerce S) (w : World S) (self : Value) (args : List Value) :
    Completion Epoch → World S → Prop where
  | missing : w.slot self = none → Action f w self args .typeError w
  | store {i e y x t} : w.slot self = some (i,e) →
      f (first args) w = some (.normal y,t) → setYear e y = some x →
      Action f w self args (.normal x) (t.put i x)
  | error {i e t} : w.slot self = some (i,e) →
      f (first args) w = some (.typeError,t) → Action f w self args .typeError t
  | abrupt {i e v t} : w.slot self = some (i,e) →
      f (first args) w = some (.throwValue v,t) → Action f w self args (.throwValue v) t

theorem Action.run (h : Action f w self args c t) :
    enter w self args (setter f) = some (c,t) := by
  cases h with
  | missing a => rw [enter,a]
  | store a b d => rw [enter,a];change finish _ _ (f _ _) = _;rw [b,finish,d];rfl
  | error a b | abrupt a b => rw [enter,a];change finish _ _ (f _ _) = _;rw [b];rfl

theorem action_iff :
    enter w self args (setter f) = some (c,t) ↔ Action f w self args c t := by
  refine ⟨?_,Action.run⟩
  intro h
  cases slot : w.slot self with
  | none => rw [enter,slot] at h;cases h;exact .missing slot
  | some p =>
    obtain ⟨i,e⟩ := p
    rw [enter,slot] at h
    change finish i e (f (first args) w) = _ at h
    cases run : f (first args) w with
    | none => rw [run] at h; cases h
    | some pair =>
      obtain ⟨r,b⟩ := pair
      rw [run] at h
      cases r with
      | typeError => cases h;exact .error slot run
      | throwValue v => cases h;exact .abrupt slot run
      | normal y =>
        cases ok : setYear e y with
        | none => rw [finish,ok] at h;cases h
        | some value => rw [finish,ok] at h;cases h;exact .store slot run ok

theorem Action.unique {d} (h : Action f w self args c t) (k : Action f w self args d u) :
    c = d ∧ t = u :=
  Prod.mk.inj (Option.some.inj (h.run.symm.trans k.run))

theorem commit (p : w.internal i = some old) (conv : f (first args) w = some (.normal y,t))
    (result : setYear old y = some out) :
    Action f w (.object i) args (.normal out) (t.put i out) ∧
    (t.put i out).heap = t.heap ∧
    (t.put i out).internal i = some out ∧
    ∀ j, j ≠ i → (t.put i out).internal j = t.internal j := by
  exact ⟨.store (by rw [World.slot,p];rfl) conv result,rfl,t.put_here _ _,
    fun _ ne => t.put_other ne _⟩

theorem abrupt {v} (p : w.internal i = some old)
    (conv : f (first args) w = some (.throwValue v,t)) :
    Action f w (.object i) args (.throwValue v) t :=
  .abrupt (by rw [World.slot,p];rfl) conv

theorem typeError (p : w.internal i = some old)
    (conv : f (first args) w = some (.typeError,t)) :
    Action f w (.object i) args .typeError t :=
  .error (by rw [World.slot,p];rfl) conv

def remap (f : Coerce S) : Coerce S := fun v w =>
  (f v w).map fun r => (r.1.map expanded,r.2)

theorem full_year (p : w.internal i = some old) (conv : f (first args) w = some (.normal y,t))
    (result : setYear old y = some out) :
    Update (.set false .fullYear) (remap f) w i [first args] (.normal out) (t.put i out) := by
  have step : remap f (first args) w = some (.normal (expanded y),t) := by
    rw [remap,conv];rfl
  exact .normal p (by decide) (single (by decide) step) (as_edit result)

end JsProof.Objects.Dates.LegacyYear
