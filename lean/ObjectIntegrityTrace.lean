import ObjectIntegrityOps

/-! Traces for integrity operations over an arbitrary object implementation. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity

open Properties

variable {S : Type} {h : Heap S} {ops : Ops S} {i : ObjectId}
  {task : Task} {k : Key} {ks : List Key} {fields : Fields} {out : Outcome S Bool}

/-- Only a normal completion starts the continuation. A failed internal
method and a thrown JS value each keep their own final heap. -/
inductive Follows {A : Type} (first : Outcome S A → Prop)
    (next : A → Heap S → Outcome S Bool → Prop) : Outcome S Bool → Prop where
  | abrupt : first (.typeError,t) → Follows first next (.typeError,t)
  | raised : first (.throwValue x,t) → Follows first next (.throwValue x,t)
  | normal : first (.normal a,t) → next a t result → Follows first next result

theorem follows_iff {A : Type} {first : Option (Outcome S A)}
    {call : A → Heap S → Option (Outcome S Bool)}
    {next : A → Heap S → Outcome S Bool → Prop}
    {start : Outcome S A → Prop} (init : ∀ result, first = some result ↔ start result)
    (run : ∀ a t, call a t = some out ↔ next a t out) :
    after first call = some out ↔ Follows start next out := by
  constructor
  · intro ok
    cases initial : first with
    | none => rw [initial] at ok; cases ok
    | some pair =>
      obtain ⟨tag,t⟩ := pair
      rw [initial] at ok
      cases tag with
      | typeError => cases ok; exact .abrupt ((init _).mp initial)
      | throwValue => cases ok; exact .raised ((init _).mp initial)
      | normal a => exact .normal ((init _).mp initial) ((run a t).mp ok)
  · intro ok
    cases ok with
    | abrupt initial | raised initial => rw [(init _).mpr initial]; rfl
    | normal initial rest => rw [(init _).mpr initial]; exact (run _ _).mpr rest

def Then {A : Type} (first : Option (Outcome S A))
    (next : A → Heap S → Outcome S Bool → Prop) :=
  Follows (fun result => first = some result) next

theorem then_iff {A : Type} {first : Option (Outcome S A)}
    {call : A → Heap S → Option (Outcome S Bool)}
    {next : A → Heap S → Outcome S Bool → Prop}
    (ok : ∀ a t, call a t = some out ↔ next a t out) :
    after first call = some out ↔ Then first next out :=
  follows_iff (fun _ => Iff.rfl) ok

def Changed (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Key) (fields : Fields) :=
  Then (ops.define h i k fields) fun yes t result =>
    if yes then (.normal true,t) = result else (.typeError,t) = result

def Visited (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Key) : Task → Outcome S Bool → Prop
  | .set .sealed => Changed ops h i k fixed
  | .set .frozen => Then (ops.own h i k) fun current t result =>
    match current with
    | none => (.normal true,t) = result
    | some d => Changed ops t i k (patch .frozen d) result
  | .check level => Then (ops.own h i k) fun current t result =>
    match current with
    | none => (.normal true,t) = result
    | some d => (.normal (passes level d),t) = result

def Trail (ops : Ops S) (i : ObjectId) (task : Task) :
    Heap S → List Key → Outcome S Bool → Prop
  | h, [], result => (.normal true,h) = result
  | h, k :: ks, result => Follows (Visited ops h i k task) (fun ok t final =>
      if ok then Trail ops i task t ks final else (.normal false,t) = final) result

def Runs (ops : Ops S) (h : Heap S) (i : ObjectId) (task : Task) :=
  Then (beginTask ops h i task) fun ok t result =>
    if ok then Then (ops.keys t i) (fun keys u => Trail ops i task u keys) result
    else (.normal false,t) = result

theorem changed_iff : changeKey ops h i k fields = some out ↔ Changed ops h i k fields out := by
  rw [changeKey,Changed]
  apply then_iff
  intro b t
  cases b <;> exact ⟨Option.some.inj,congrArg some⟩

theorem visit_iff : visit ops h i k task = some out ↔ Visited ops h i k task out := by
  cases task with
  | set level =>
    cases level with
    | sealed => exact changed_iff
    | frozen =>
      rw [visit,Visited]
      apply then_iff
      intro found t
      cases found with
      | none => exact ⟨Option.some.inj,congrArg some⟩
      | some => exact changed_iff
  | check level =>
    rw [visit,Visited]
    apply then_iff
    intro found t
    cases found <;> exact ⟨Option.some.inj,congrArg some⟩

theorem walk_iff : walk ops i task h ks = some out ↔ Trail ops i task h ks out := by
  induction ks generalizing h with
  | nil => rw [walk,Trail]; exact ⟨Option.some.inj,congrArg some⟩
  | cons k ks ih =>
    rw [walk,Trail]
    apply follows_iff (fun _ => visit_iff)
    intro ok t
    cases ok with
    | false => exact ⟨Option.some.inj,congrArg some⟩
    | true => exact ih

theorem run_iff : run ops h i task = some out ↔ Runs ops h i task out := by
  rw [run,Runs]
  apply then_iff
  intro ok t
  cases ok with
  | false => exact ⟨Option.some.inj,congrArg some⟩
  | true => exact then_iff (fun _ _ => walk_iff)

theorem Runs.unique {a b : Outcome S Bool} (first : Runs ops h i task a) (second : Runs ops h i task b) :
    a = b :=
  Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

end JsProof.Objects.Integrity
