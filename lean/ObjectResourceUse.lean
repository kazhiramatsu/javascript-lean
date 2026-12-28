import ObjectResourceCall
import ObjectRules
import ObjectAssignPlan

/-! ECMA-262 draft §§7.5.1–7.5.3. The asynchronous search falls
back only on a nullish GetMethod result. The second lookup uses the
first lookup's post-state. Registration captures a method identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources

structure Lookup (S : Type) where
  symbol : Kind → SymbolId
  call : Calls (Slots S)
  callable : State S → ObjectId → Bool

variable {S : Type}

abbrev Fetch (S : Type) := Outcome (Slots S) (Option ObjectId)

def classify (l : Lookup S) (t : State S) : Completion Value → Completion (Option ObjectId)
  | .normal (.primitive .null) | .normal (.primitive .undef) => .normal none
  | .normal (.object f) => if l.callable t f then .normal (some f) else .typeError
  | .throwValue e => .throwValue e
  | _ => .typeError

def fetch (l : Lookup S) (k : Kind) (i : ObjectId) (h : State S) : Option (Fetch S) := do
  let (c,t) ← get l.call h i (.symbol (l.symbol k)) (.object i) h.nodes.length
  return (classify l t c,t)

def Fetched (l : Lookup S) (k : Kind) (i : ObjectId) (h : State S) (r : Fetch S) : Prop :=
  ∃ c t, Get l.call h i (.symbol (l.symbol k)) (.object i) h.nodes.length (c,t) ∧
    r = (classify l t c,t)

theorem fetch_iff {l : Lookup S} {k i h r} :
    fetch l k i h = some r ↔ Fetched l k i h r := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,found,last⟩ := Assign.bind_some_iff.mp ok
    exact ⟨c,t,get_iff.mpr found,(Option.some.inj last).symm⟩
  · rintro ⟨c,t,read,rfl⟩
    rw [fetch,get_iff.mp read]
    rfl

abbrev Selection (S : Type) := Outcome (Slots S) (Option Entry)

def collect (asyncFallback : Bool) (i : ObjectId) (r : Fetch S) : Selection S :=
  (match r.1 with
   | .normal (some f) =>
     .normal (some (if asyncFallback then .wrapped f i else .use f i))
   | .throwValue e => .throwValue e
   | _ => .typeError,r.2)

def method (l : Lookup S) (k : Kind) (i : ObjectId) (h : State S) :
    Option (Selection S) := do
  let first ← fetch l k i h
  match k,first with
  | .async,(.normal none,t) => return collect true i (← fetch l .sync i t)
  | _,_ => return collect false i first

def select (l : Lookup S) (k : Kind) (x : Value) (h : State S) : Option (Selection S) :=
  match x with
  | .primitive .undef | .primitive .null =>
    some (.normal (if k = .async then some .awaitOnly else none),h)
  | .object i => method l k i h
  | _ => some (.typeError,h)

variable {l : Lookup S} {h t u : State S} {i f : ObjectId} {k : Kind}

theorem chosen (first : Fetched l k i h (.normal (some f),t)) :
    select l k (.object i) h = some (.normal (some (.use f i)),t) := by
  rw [select,method,fetch_iff.mpr first]
  cases k <;> rfl

theorem fallback (first : Fetched l .async i h (.normal none,t))
    (second : Fetched l .sync i t (.normal (some f),u)) :
    select l .async (.object i) h = some (.normal (some (.wrapped f i)),u) := by
  rw [select,method,fetch_iff.mpr first]
  simp only [Option.bind_eq_bind,Option.bind_some,fetch_iff.mpr second]
  rfl

theorem bad_method (first : Fetched l k i h (.typeError,t)) :
    select l k (.object i) h = some (.typeError,t) := by
  rw [select,method,fetch_iff.mpr first]
  cases k <;> rfl

theorem getter_threw (first : Fetched l k i h (.throwValue e,t)) :
    select l k (.object i) h = some (.throwValue e,t) := by
  rw [select,method,fetch_iff.mpr first]
  cases k <;> rfl

end JsProof.Objects.Resources
