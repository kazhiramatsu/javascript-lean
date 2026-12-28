import ObjectArraySort

/-!
The post-2026 draft of §23.1.3.30 adds a step 4 immediately after
LengthOfArrayLike. Both published editions (2025, 2026) instead continue
through SortIndexedProperties even for a singleton. The new rule applies
only to the mutating method. A copying call retains allocation, reads
and element creation. Both paths respect all effects during preparation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySort.Draft
open Values

variable {S : Type}

def skip (p : Plan) : Bool := decide (p.method = .sort ∧ p.length ≤ 1)

def resume (ops : Ops S) (fuel : Nat) (p : Plan) (t : Heap S) :
    Option (Outcome S Value) := do
  let observed ← scan ops p t 0 [] fuel
  Outcome.bind observed fun vs u => do
    let result ← sorted p.key vs
    let writes ← ArrayRange.perform ops.range u (script p result)
    return Outcome.map (fun _ => .object p.target) writes

def invoke (ops : Ops S) (h : Heap S) (r : Request) (fuel : Nat) :
    Option (Outcome S Value) := do
  let setup ← prepare ops h r
  Outcome.bind setup fun p t =>
    if skip p then some (.normal (.object p.source), t) else resume ops fuel p t

inductive Executes (ops : Ops S) (h : Heap S) (r : Request) : Outcome S Value → Nat → Prop
  | typeError : prepare ops h r = some (.typeError,t) → Executes ops h r (.typeError,t) 0
  | thrown : prepare ops h r = some (.throwValue e,t) → Executes ops h r (.throwValue e,t) 0
  | short : prepare ops h r = some (.normal p,t) → p.method = .sort → p.length ≤ 1 →
      Executes ops h r (.normal (.object p.source),t) 0
  | full : prepare ops h r = some (.normal p,t) → ¬ (p.method = .sort ∧ p.length ≤ 1) →
      ArraySort.Executes ops h r out n → Executes ops h r out n

variable {ops : Ops S} {h t : Heap S} {p : Plan} {r : Request}
  {fuel : Nat} {out : Outcome S Value}

theorem early (ok : prepare ops h r = some (.normal p,t))
    (mode : p.method = .sort) (size : p.length ≤ 1) :
    invoke ops h r fuel = some (.normal (.object p.source),t) := by
  have yes : skip p = true := decide_eq_true ⟨mode,size⟩
  rw [invoke,ok]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [yes,ite_eq_left rfl]

theorem unchanged (ok : prepare ops h r = some (.normal p,t))
    (keep : ¬ (p.method = .sort ∧ p.length ≤ 1)) :
    invoke ops h r fuel = ArraySort.invoke ops h r fuel := by
  have no : skip p = false := decide_eq_false keep
  rw [invoke,ArraySort.invoke,ok]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [no]
  rfl

theorem invoke_iff : invoke ops h r fuel = some out ↔
    ∃ n, Executes ops h r out n ∧ n ≤ fuel := by
  constructor
  · intro ok
    obtain ⟨⟨setup,t⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
    cases setup with
    | typeError => cases rest; exact ⟨_,.typeError start,Nat.zero_le _⟩
    | throwValue => cases rest; exact ⟨_,.thrown start,Nat.zero_le _⟩
    | normal p =>
      by_cases cond : p.method = .sort ∧ p.length ≤ 1
      · rw [early start cond.1 cond.2] at ok
        cases ok
        exact ⟨_,.short start cond.1 cond.2,Nat.zero_le _⟩
      · rw [unchanged start cond] at ok
        obtain ⟨n,ran,room⟩ := ArraySort.invoke_iff.mp ok
        exact ⟨n,.full start cond ran,room⟩
  · rintro ⟨n,ran,room⟩
    cases ran with
    | typeError start | thrown start => rw [invoke,start]; rfl
    | short start mode size => exact early start mode size
    | full start cond ran =>
      rw [unchanged start cond]
      exact ArraySort.invoke_iff.mpr ⟨_,ran,room⟩

theorem deterministic {m n : Nat} {out' : Outcome S Value}
    (a : Executes ops h r out m) (b : Executes ops h r out' n) : out = out' :=
  Option.some.inj ((invoke_iff.mpr ⟨m,a,Nat.le_add_right _ n⟩).symm.trans
    (invoke_iff.mpr ⟨n,b,Nat.le_add_left _ m⟩))

theorem after_length {i : ObjectId} {u : Heap S} {key : Keyer} {len : ArraySearch.Offset}
    (method : r.method = .sort)
    (valid : ops.comparison h r.comparator = some (some key))
    (box : ArraySearch.toObject ops.range.edit.base h r.receiver = some (.normal i,t))
    (size : ArrayEdit.measure ops.range.edit t i = some (.normal len,u))
    (tiny : ArraySearch.toLength len ≤ 1) :
    Executes ops h r (.normal (.object i),u) 0 := by
  have setup := captured valid box size
  rw [method,same_receiver] at setup
  exact .short setup rfl tiny

end JsProof.Objects.ArraySort.Draft
