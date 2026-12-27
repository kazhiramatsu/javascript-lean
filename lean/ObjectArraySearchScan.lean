import ObjectArraySearchProbe

/-! The bounded evaluator spends fuel only on indexed positions.
Undersupplying fuel cannot prove a false miss. The independent relation
quantifies over arbitrary finite traversals and has a unique trace. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySearch

structure Trail (S : Type) where
  result : Completion (Option Nat)
  heap : Heap S
  keys : List Nat
  deriving Repr, DecidableEq

variable {S : Type}

def Trail.prepend (k : Nat) (t : Trail S) : Trail S := {t with keys := k :: t.keys}

structure Query (S : Type) where
  ops : Ops S
  method : Method
  receiver : ObjectId
  needle : Value
  window : Window

def Query.atPosition (q : Query S) (h : Heap S) (p : Nat) :=
  probe q.ops q.method h q.receiver (q.window.index p)

def Query.stop (q : Query S) (p : Nat) :=
  decideStep q.method q.needle (q.window.index p)

def Query.scan (q : Query S) (h : Heap S) (p : Nat) : Nat → Option (Trail S)
  | 0 => if p < q.window.count then none else some ⟨.normal none,h,[]⟩
  | n+1 =>
    if p < q.window.count then
      (q.atPosition h p).bind fun (observed,next) =>
        match q.stop p observed with
        | some result => some ⟨result,next,[q.window.index p]⟩
        | none => (q.scan next (p+1) n).map (Trail.prepend (q.window.index p))
    else some ⟨.normal none,h,[]⟩

inductive Visits (q : Query S) : Heap S → Nat → Trail S → Prop where
  | done : ¬ p < q.window.count → Visits q h p ⟨.normal none,h,[]⟩
  | stop : p < q.window.count → q.atPosition h p = some (observed,t) →
      q.stop p observed = some result → Visits q h p ⟨result,t,[q.window.index p]⟩
  | more : p < q.window.count → q.atPosition h p = some (observed,t) →
      q.stop p observed = none → Visits q t (p+1) rest →
      Visits q h p (rest.prepend (q.window.index p))

variable {q : Query S} {h : Heap S} {p fuel : Nat} {out other : Trail S}

theorem Visits.run (steps : Visits q h p out) (room : out.keys.length ≤ fuel) :
    q.scan h p fuel = some out := by
  induction steps generalizing fuel with
  | done endPos => cases fuel <;> rw [Query.scan,ite_eq_right endPos]
  | stop valid observed stop =>
    cases fuel with
    | zero => cases room
    | succ n =>
      rw [Query.scan,ite_eq_left valid,observed]
      dsimp only [Option.bind]
      rw [stop]
  | more valid observed missed _ ih =>
    cases fuel with
    | zero => cases room
    | succ n =>
      rw [Query.scan,ite_eq_left valid,observed]
      dsimp only [Option.bind]
      rw [missed]
      dsimp only
      rw [ih (Nat.le_of_succ_le_succ room)]
      rfl

theorem scan_iff : q.scan h p fuel = some out ↔ Visits q h p out ∧ out.keys.length ≤ fuel := by
  refine ⟨?_,fun pair => pair.1.run pair.2⟩
  intro ok
  induction fuel generalizing h p out with
  | zero =>
    rw [Query.scan] at ok
    split at ok
    · cases ok
    · next finished => cases ok; exact ⟨.done finished,Nat.zero_le _⟩
  | succ n ih =>
    rw [Query.scan] at ok
    split at ok
    · next active =>
      obtain ⟨⟨observed,next⟩,probe,rest⟩ := Assign.bind_some_iff.mp ok
      dsimp only at rest
      cases hit : q.stop p observed with
      | some result =>
        rw [hit] at rest
        cases rest
        exact ⟨.stop active probe hit,Nat.succ_le_succ (Nat.zero_le _)⟩
      | none =>
        rw [hit] at rest
        obtain ⟨tail,ran,eq⟩ := Assign.map_some rest
        cases eq
        obtain ⟨steps,room⟩ := ih ran
        exact ⟨.more active probe hit steps,Nat.succ_le_succ room⟩
    · next finished => cases ok; exact ⟨.done finished,Nat.zero_le _⟩

theorem Visits.deterministic (a : Visits q h p out) (b : Visits q h p other) : out = other :=
  Option.some.inj ((a.run (Nat.le_add_right _ other.keys.length)).symm.trans
    (b.run (Nat.le_add_left _ out.keys.length)))

theorem scan_mono {larger : Nat} (ok : q.scan h p fuel = some out) (extra : fuel ≤ larger) :
    q.scan h p larger = some out := by
  obtain ⟨steps,room⟩ := scan_iff.mp ok
  exact steps.run (Nat.le_trans room extra)

def schedule (w : Window) (p : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => w.index p :: schedule w (p+1) n

theorem Visits.schedule (steps : Visits q h p out) :
    out.keys = ArraySearch.schedule q.window p out.keys.length := by
  induction steps with
  | done | stop => rfl
  | more _ _ _ _ ih => exact congrArg (List.cons _) ih

theorem Visits.bound (steps : Visits q h p out) : out.keys.length ≤ q.window.count - p := by
  induction steps with
  | done => exact Nat.zero_le _
  | stop valid _ _ => exact Nat.lt_sub_iff_add_lt.mpr (by rw [List.length_nil,Nat.zero_add]; exact valid)
  | @more p _ _ _ rest valid _ _ _ ih =>
    have inside : rest.keys.length + p < q.window.count := by
      have room : rest.keys.length + (p+1) ≤ q.window.count :=
        Nat.add_le_of_le_sub valid ih
      rw [Nat.add_succ] at room
      exact room
    exact Nat.lt_sub_iff_add_lt.mpr inside

theorem scan_complete (steps : Visits q h 0 out) :
    q.scan h 0 q.window.count = some out := steps.run steps.bound

end JsProof.Objects.ArraySearch
