import ObjectTypedImmutable
import ObjectTypedStaticLaws

/-!
TC39 Immutable ArrayBuffers proposal §§23.2.2.1–2 and 23.2.4.2.
Follow the normal from/of machine up to the constructor result.
The only changed transition is validation for write access. An
unsupported transition cannot establish the typed validation error.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.TypedArrays.Immutable.Machine
open Static (Ops Context Frame Route End Phase)
variable {S : Type}

def next (ops : Ops S) (locked : Protection) (h : Heap S) (route : Route)
    (value : Value) : Frame :=
  match check (ops.slots h) (ops.load h) locked .write value with
  | .denied _ | .offset .. => .stop .validate .typeError
  | .valid w =>
    match Static.inspected route.size (.normal w) with
    | .normal v => .poll v.id 0 route
    | .typeError => .stop .validate .typeError
    | .throwValue e => .stop .validate (.throwValue e)

structure Pending (S : Type) where
  route : Route
  value : Value
  heap : Heap S

def active : Frame → Bool
  | .validate .. => false
  | _ => true

def pause (ctx : Context) (ops : Ops S) : Nat → Heap S → Frame → Option (Pending S)
  | 0,_,_ => none
  | n+1,h,p =>
    match p with
    | .validate route v => some ⟨route,v,h⟩
    | other => do
      let (q,t) ← Static.tick ctx ops h other
      pause ctx ops n t q

inductive Reaches (ctx : Context) (ops : Ops S) : Heap S → Frame → Pending S → Prop where
  | inspect : Reaches ctx ops h (.validate route v) ⟨route,v,h⟩
  | more : active p = true → Static.Step ctx ops h p t q →
      Reaches ctx ops t q out → Reaches ctx ops h p out

variable {ops : Ops S} {ctx : Context} {p : Frame} {h : Heap S}
  {i : ObjectId} {v : View} {x : Value} {out : Pending S}
  {locked : Protection} {n : Nat}

theorem advance (live : active p = true) :
    pause ctx ops (n+1) h p =
      ((Static.tick ctx ops h p).bind fun step => pause ctx ops n step.2 step.1) := by
  cases p <;> first | rfl | cases live

theorem reached (eq : pause ctx ops n h p = some out) : Reaches ctx ops h p out := by
  induction n generalizing h p with
  | zero => cases eq
  | succ n ih =>
    cases ready : active p with
    | true =>
      rw [advance ready] at eq
      obtain ⟨⟨q,t⟩,step,rest⟩ := Assign.bind_some_iff.mp eq
      exact .more ready (Static.tick_iff.mp step) (ih rest)
    | false =>
      cases p <;> first | (cases eq;exact .inspect) | cases ready

theorem Reaches.complete (steps : Reaches ctx ops h p out) :
    ∃ k, ∀ m, k ≤ m → pause ctx ops m h p = some out := by
  induction steps with
  | inspect =>
    refine ⟨1,?_⟩
    intro m bound
    cases m with
    | zero => cases bound
    | succ => rfl
  | more live step _ ih =>
    obtain ⟨k,ready⟩ := ih
    refine ⟨k+1,?_⟩
    intro m bound
    cases m with
    | zero => cases bound
    | succ m =>
      rw [advance live,Static.tick_iff.mpr step]
      exact ready m (Nat.le_of_succ_le_succ bound)

theorem Reaches.unique (a : Reaches ctx ops h p out) (b : Reaches ctx ops h p other) :
    out = other := by
  obtain ⟨n,left⟩ := a.complete
  obtain ⟨m,right⟩ := b.complete
  exact Option.some.inj ((left (n+m) (Nat.le_add_right _ _)).symm.trans
    (right (n+m) (Nat.le_add_left _ _)))

theorem locked_at (slot : read (ops.slots h) x = some (i,v))
    (protectedData : locked v.buffer = true) (route : Route) :
    next ops locked h route x = .stop .validate .typeError := by
  rw [next,write_locked slot protectedData]

theorem ordinary (slot : read (ops.slots h) x = some (i,v))
    (mutable : locked v.buffer = false) (route : Route) :
    next ops locked h route x = Static.select ops h route x := by
  have same := write_agrees slot mutable (ops.load h)
  unfold next Static.select Static.validateResult
  cases c : check (ops.slots h) (ops.load h) locked .write x <;>
    rw [c] at same <;> first | cases same | rw [← Option.some.inj same];rfl

def Ends (ctx : Context) (ops : Ops S) (lock : Heap S → Protection) (start : Heap S)
    (endHeap : Heap S) (p : Frame) :=
  ∃ out, Reaches ctx ops start .start out ∧ endHeap = out.heap ∧
    next ops (lock out.heap) out.heap out.route out.value = p

theorem only {lock : Heap S → Protection} (run : Reaches ctx ops h .start out)
    (slot : read (ops.slots out.heap) out.value = some (i,v))
    (protectedData : lock out.heap v.buffer = true) :
    Ends ctx ops lock h t q ↔ t = out.heap ∧ q = .stop .validate .typeError := by
  have final := locked_at slot protectedData out.route
  constructor
  · rintro ⟨_,other,t,eq⟩
    cases run.unique other
    exact ⟨t,eq.symm.trans final⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,run,rfl,final⟩

end JsProof.Objects.TypedArrays.Immutable.Machine
