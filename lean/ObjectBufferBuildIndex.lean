import ObjectBufferBuildInput

/-!
Complete the ToIndex conversion before touching a later argument. Both internal
slot absence and ECMAScript errors differ from a missing partial interpretation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Build
open JsProof.Values

def next (a : Option (Step α)) (k : α → State → Option (Step β)) : Option (Step β) :=
  match a with
  | none => none
  | some (.error e,t) => some (.error e,t)
  | some (.ok x,t) => k x t

inductive Then (P : Step α → Prop) (K : α → State → Step β → Prop) : Step β → Prop where
  | failed : P (.error e,t) → Then P K (.error e,t)
  | resumed : P (.ok x,t) → K x t out → Then P K out

theorem then_iff {a : Option (Step α)} {k : α → State → Option (Step β)}
    {P : Step α → Prop} {K : α → State → Step β → Prop}
    (first : ∀ u, a = some u ↔ P u) (after : ∀ x t u, k x t = some u ↔ K x t u) :
    next a k = some out ↔ Then P K out := by
  constructor
  · intro ok
    unfold next at ok
    split at ok
    · cases ok
    · cases ok; exact .failed ((first _).mp rfl)
    · exact .resumed ((first _).mp rfl) ((after ..).mp ok)
  · intro yes
    cases yes with
    | failed error => rw [(first _).mpr error]; rfl
    | resumed success tail => rw [(first _).mpr success]; exact (after ..).mpr tail

def capture : Outcome (List Event) α → Step α
  | (.normal x,t) => (.ok x,t)
  | (.typeError,t) => (.error .type,t)
  | (.throwValue x,t) => (.error (.thrown x),t)

def index (x : Number) (h : State) : Option (Step Nat) :=
  match DataViews.toIndex x with
  | .ok n => some (.ok n,h)
  | .error _ => some (.error .range,h)

def convert (r : Request) (v : Value) (h : State) :=
  next ((number r v h).map capture) index

abbrev Returned (P : Outcome (List Event) α → Prop) (t : Step α) :=
  ∃ u, P u ∧ capture u = t

theorem captured {a : Option (Outcome (List Event) α)} {P : Outcome (List Event) α → Prop}
    (seen : ∀ y, a = some y ↔ P y) :
    a.map capture = some t ↔ Returned P t := by
  constructor
  · intro eq
    cases step : a with
    | none => rw [step] at eq;cases eq
    | some y => rw [step] at eq; exact ⟨y,(seen _).mp step,Option.some.inj eq⟩
  · rintro ⟨y,yes,rfl⟩
    rw [(seen _).mpr yes];rfl

def Converted (r : Request) (v : Value) (h : State) :=
  Then (Returned (Strings.Coerced (ops r) h v .number (ops r).codec.asNumber))
    (fun x t out => index x t = some out)

theorem convert_iff : convert r v h = some out ↔ Converted r v h out :=
  then_iff (fun _ => captured (fun _ => number_iff)) (fun _ _ _ => Iff.rfl)

theorem index_iff {x h n t} : index x h = some (.ok n,t) ↔
    h = t ∧ ArraySearch.truncate x = .natural n ∧ n ≤ ArraySearch.limit := by
  constructor
  · intro eq
    unfold index at eq
    split at eq
    · rename_i ok
      cases eq;exact ⟨rfl,DataViews.toIndex_iff.mp ok⟩
    · cases eq
  · rintro ⟨rfl,ok⟩
    rw [index,DataViews.toIndex_iff.mpr ok]

def optional (r : Request) (v : Value) (h : State) : Option (Step (Option Nat)) :=
  match v with
  | .primitive .undef => some (.ok none,h)
  | other => next (convert r other h) fun n t => some (.ok (some n),t)

def maxOption (r : Request) (h : State) : Option (Step (Option Nat)) :=
  match r.options.value with
  | .object i =>
    next ((get (getter r) (mark h .getMax) i maxKey (.object i) 3).map capture) (optional r)
  | _ => some (.ok none,h)

def CheckedMax (r : Request) (h : State) : Step (Option Nat) → Prop :=
  match r.options.value with
  | .object i => Then (Returned (Get (getter r) (mark h .getMax) i maxKey (.object i) 3))
      (fun v t out => optional r v t = some out)
  | _ => fun out => (.ok none,h) = out

theorem max_iff : maxOption r h = some out ↔ CheckedMax r h out := by
  unfold maxOption CheckedMax
  cases r.options.value with
  | object i => exact then_iff (fun _ => captured (fun _ => get_iff.symm)) (fun _ _ _ => Iff.rfl)
  | _ => exact ⟨Option.some.inj,congrArg some⟩

def prototype (r : Request) (h : State) : Option (Step ObjectId) :=
  next ((get (getter r) (mark h .getPrototype) 3 protoKey (.object 3) 2).map capture)
    fun v t => some (.ok (match v with | .object i => i | _ => 4),t)

def Selected (r : Request) (h : State) :=
  Then (Returned (Get (getter r) (mark h .getPrototype) 3 protoKey (.object 3) 2))
    (fun v t out => (Except.ok (match v with | .object i => i | _ => 4),t) = out)

theorem prototype_iff : prototype r h = some out ↔ Selected r h out :=
  then_iff (fun _ => captured (fun _ => get_iff.symm))
    (fun _ _ _ => ⟨Option.some.inj,congrArg some⟩)

end JsProof.Objects.Buffers.Build
