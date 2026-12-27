import Test262BindingScript
import Test262BindingParameters

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

/-!
The certificate establishes a complete sequence of successful steps in
the actual order of the Script. The throws case contains the constructor
and the resulting state of the failing evaluation. Matching an expected
error never discards heap writes or an iterator's final position.
-/

theorem bind_normal_iff {a : Action α} {k : α → Action β} {s t result} :
    (a >>= k).run s = some (.ok result,t) ↔
    ∃ v middle, a.run s = some (.ok v,middle) ∧ (k v).run middle = some (.ok result,t) := by
  constructor
  · intro ok
    cases seen : a.run s with
    | none => rw [unknown_bind seen] at ok; cases ok
    | some r =>
      rcases r with ⟨v,middle⟩
      cases v with
      | error e => rw [abrupt_bind seen] at ok; cases ok
      | ok v =>
        rw [normal_bind seen] at ok
        exact ⟨v,middle,rfl,ok⟩
  · rintro ⟨v,u,h,tail⟩
    rw [normal_bind h]
    exact tail

theorem then_normal_iff {a b : Action Unit} {s t} :
    (do a; b : Action Unit).run s = some (.ok (), t) ↔
    ∃ u, a.run s = some (.ok (),u) ∧ b.run u = some (.ok (),t) := by
  change (a >>= fun _ => b).run s = _ ↔ _
  rw [bind_normal_iff]
  exact ⟨fun ⟨_,u,left,right⟩ => ⟨u,left,right⟩, fun ⟨u,l,r⟩ => ⟨(),u,l,r⟩⟩

inductive Sequence (f : α → Action Unit) : State → List α → State → Prop where
  | done : Sequence f s [] s
  | cons : (f x).run s = some (.ok (),u) → Sequence f u xs t → Sequence f s (x :: xs) t

theorem sequence_iff {f : α → Action Unit} {s xs t} :
    (commands f xs).run s = some (.ok (),t) ↔ Sequence f s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .done
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [commands,then_normal_iff]
    constructor
    · rintro ⟨m,h,rest⟩
      exact .cons h (ih.mp rest)
    · intro h
      cases h with
      | cons accepted tail => exact ⟨_, accepted, ih.mpr tail⟩

theorem Sequence.unique {f : α → Action Unit} {s xs t u}
    (a : Sequence f s xs t) (b : Sequence f s xs u) : t = u := by
  have e := (sequence_iff.mpr a).symm.trans (sequence_iff.mpr b)
  cases e
  rfl

inductive Observed (a : Action Unit) (s : State) : Option Error → State → Prop where
  | normal : a.run s = some (.ok (), t) → Observed a s none t
  | caught : a.run s = some (.error e,t) →
      Observed a s (some e) { t.push .asserted with checks := t.checks + 1 }

theorem Observed.unique {a s e d u v} (p : Observed a s e u) (q : Observed a s d v) :
    e = d ∧ u = v := by
  cases p with
  | normal left =>
    cases q with
    | normal right => cases left.symm.trans right; exact ⟨rfl,rfl⟩
    | caught right => cases left.symm.trans right
  | caught left =>
    cases q with
    | normal right => cases left.symm.trans right
    | caught right => cases left.symm.trans right; exact ⟨rfl,rfl⟩

theorem attempt_iff {helpers p s t} : (attempt helpers p).run s = some (.ok (),t) ↔
    Observed (dispatch helpers p) s p.expected t := by
  rw [attempt]
  cases p.expected with
  | none =>
    constructor
    · exact .normal
    · intro h; cases h; assumption
  | some e =>
    rw [observed_iff]
    constructor
    · rintro ⟨u,h,rfl⟩; exact .caught h
    · intro h; cases h; exact ⟨_, by assumption, rfl⟩

structure Execution (helpers : Bool) (p : Program) (final : State) : Prop where
  complete : ∃ prepared receiver previous outer,
    Sequence initial (entryState p) p.setup prepared ∧
    (publishHolder p.site).run prepared = some (.ok (), receiver) ∧
    Observed (dispatch helpers p) receiver p.expected previous ∧
    leaveScope.run previous = some (.ok (),outer) ∧
    Sequence (test helpers) outer p.after final

theorem run_iff {helpers p final} :
    (run helpers p).run (entryState p) = some (.ok (),final) ↔ Execution helpers p final := by
  rw [run, then_normal_iff]
  constructor
  · rintro ⟨prepared,head,rest⟩
    obtain ⟨holder,obj,more⟩ := then_normal_iff.mp rest
    obtain ⟨u,seen,more⟩ := then_normal_iff.mp more
    obtain ⟨v,left,tail⟩ := then_normal_iff.mp more
    exact ⟨prepared,holder,u,v,sequence_iff.mp head,obj,attempt_iff.mp seen,left,sequence_iff.mp tail⟩
  · intro h
    obtain ⟨prepared,holder,u,v,head,obj,seen,left,tail⟩ := h.complete
    exact ⟨prepared,sequence_iff.mpr head,then_normal_iff.mpr ⟨holder,obj,
      then_normal_iff.mpr ⟨u,attempt_iff.mpr seen,then_normal_iff.mpr ⟨v,left,sequence_iff.mpr tail⟩⟩⟩⟩

theorem Execution.unique {helpers p a b} (x : Execution helpers p a) (y : Execution helpers p b) :
    a = b := by
  cases (run_iff.mpr x).symm.trans (run_iff.mpr y)
  rfl

theorem checked_iff {helpers p} : Program.check p helpers = true ↔
    ∃ final, Execution helpers p final := by
  constructor
  · intro h
    rw [Program.check] at h
    cases exec : (run helpers p).run (entryState p) with
    | none => rw [exec] at h; cases h
    | some r =>
      rcases r with ⟨v,final⟩
      cases v with
      | error => rw [exec] at h; cases h
      | ok u => exact ⟨final,run_iff.mp exec⟩
  · rintro ⟨t,h⟩
    rw [Program.check, run_iff.mpr h]

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p final, LexedWith lexAll strict effective ts ∧
    parse ts = some p ∧ Execution helpers p final

theorem pass {helpers : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some p)
    (evaluated : p.check helpers = true) (strict : Bool) :
    Pass helpers strict (script strict src) := by
  obtain ⟨t,h⟩ := checked_iff.mp evaluated
  exact ⟨ts,p,t,lexedWith lexAll bind comment tokenized strict,parsed,h⟩

end JsProof.Test262.Destructuring
