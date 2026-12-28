import Test262TryIntegerEffect
import NumberPrecision

/-!
The constructor returns a fresh implicit receiver. One clean write to value and the exact postfix increment are recorded. The final Script value is the newest receiver. Its descriptor theorem quantifies over all implementation-provided ReferenceError message text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryInteger
open Values (Number Text)
open GeneratorMeta (unpack repack)

structure Call where
  value : Number
  expected : Bool
  deriving Lean.ToExpr

structure Record where
  id : Nat
  arg : Number
  down : Number
  isNaNCalled : Bool
  field : Write

structure State where
  i : Nat
  newest : List Record := []

def State.emit (s : State) (x : Number) (g : Guard) (w : Write) : State :=
  ⟨s.i+1,⟨s.newest.length,x,g.rounded,g.checkedNaN,w⟩::s.newest⟩

def construct (c : Call) (s : State) : Option State := do
  let g ← query c.value
  let w ← commit c.value g.throws c.expected
  guard (decide (s.i+1 ≤ 2^53))
  pure (s.emit c.value g w)

def Constructed (c : Call) (s t : State) : Prop :=
  ∃ g e w, query c.value = some g ∧
    Execution c.value g.throws c.expected (.normal (some .undef),e) ∧
    e.failed = 0 ∧ e.writes = [w] ∧ s.i+1 ≤ 2^53 ∧ t = s.emit c.value g w

theorem construct_iff {c s t} : construct c s = some t ↔ Constructed c s t := by
  constructor
  · intro hit
    obtain ⟨g,first,hit⟩ := unpack hit
    obtain ⟨w,done,hit⟩ := unpack hit
    obtain ⟨_,inc,eq⟩ := unpack hit
    obtain ⟨e,exec,safe,field⟩ := commit_iff.mp done
    exact ⟨g,e,w,first,exec,safe,field,of_decide_eq_true (GeneratorMeta.guarded inc),
      (Option.some.inj eq).symm⟩
  · rintro ⟨g,e,w,first,exec,safe,field,bound,rfl⟩
    refine repack first (repack (commit_iff.mpr ⟨e,exec,safe,field⟩)
      (repack (x := ()) ?_ rfl))
    unfold guard;rw [ite_eq_left (decide_eq_true bound)];rfl

theorem Constructed.exact {c s t} (ok : Constructed c s t) :
    ∃ r, t.newest = r::s.newest ∧ r.id = s.newest.length ∧
      Floor c.value r.down ∧ r.arg = c.value ∧ r.isNaNCalled = !c.expected ∧
      r.field = finalWrite c.value c.expected ∧ (c.expected = false ↔ Admitted c.value) ∧
      t.i = s.i+1 ∧
      (Number.ofNat t.i).finiteUnits = some (false,t.i * 2^1074) := by
  obtain ⟨g,e,w,first,exec,safe,field,bound,rfl⟩ := ok
  obtain ⟨floor,checked,good⟩ := query_spec first
  obtain ⟨eq,rfl⟩ := success_iff.mp ⟨exec,safe⟩
  have same := (List.cons.inj field).1
  rw [eq] at checked good same
  exact ⟨_,rfl,rfl,floor,rfl,checked,same.symm,good,rfl,
    Number.int_exact (z := .ofNat (s.i+1)) bound⟩

theorem Constructed.descriptor {c s t} (ok : Constructed c s t)
    (message testMessage : Text) (prototype : Nat) :
    ∃ r, t.newest = r::s.newest ∧
      (r.field.instance message testMessage prototype).own (GeneratorMeta.key "value") =
      some (.data ((finalWrite c.value c.expected).value message testMessage) true true true) := by
  obtain ⟨r,eq,_,_,_,_,val,_⟩ := ok.exact
  exact ⟨r,eq,by rw [val];apply property⟩

def run : List Call → State → Option State
  | [],s => some s
  | c::cs,s => do run cs (← construct c s)

inductive Trace : List Call → State → State → Prop where
  | nil : Trace [] s s
  | more : Constructed c s t → Trace cs t w → Trace (c::cs) s w

theorem run_iff {cs s t} : run cs s = some t ↔ Trace cs s t := by
  constructor
  · induction cs generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons c cs ih =>
      intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .more (construct_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | more h _ ih => exact repack (construct_iff.mpr h) ih

theorem Trace.count {cs s t} (ok : Trace cs s t) :
    t.i = s.i + cs.length ∧ t.newest.length = s.newest.length + cs.length := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | more h _ ih =>
    obtain ⟨r,eq,_,_,_,_,_,_,inc,_⟩ := h.exact
    rw [ih.1,ih.2,eq,inc,List.length_cons,List.length_cons,Nat.add_assoc,Nat.add_assoc,
      Nat.add_comm 1 _]
    exact ⟨rfl,rfl⟩

structure Program where
  first : Nat
  calls : List Call
  deriving Lean.ToExpr

def check (p : Program) := (run p.calls ⟨p.first,[]⟩).isSome

def Observed (p : Program) := ∃ t, Trace p.calls ⟨p.first,[]⟩ t ∧
  t.i = p.first + p.calls.length ∧ t.newest.length = p.calls.length

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases eq : run p.calls ⟨p.first,[]⟩ with
    | none => rw [eq] at h;cases h
    | some s =>
      have ran := run_iff.mp eq
      exact ⟨s,ran,ran.count.1,ran.count.2.trans (Nat.zero_add _)⟩
  · rintro ⟨_,ran,_⟩
    rw [check,run_iff.mpr ran]
    rfl

end JsProof.Test262.TryInteger
