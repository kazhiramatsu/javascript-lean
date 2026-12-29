import ObjectBoxing
import ObjectExoticPrimitive

/-!
ECMA-262 §21.4.4.37. Date.prototype.toJSON is generic. After
ToObject, a non-finite numeric primitive returns null early. Other
successful conversions proceed to Invoke with an empty argument list.
Every continuation uses the heap left by its predecessor.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Dates.ToJSON
open Conversion

structure Ops (S : Type) where
  box : Boxing.Realm S
  conv : Operations S
  symbol : SymbolId

def isoKey : Key := .string [116,111,73,83,79,83,116,114,105,110,103]

def nonfinite : Value → Bool
  | .primitive (.number n) => !n.isFinite
  | _ => false

variable {S : Type} {ops : Ops S} {h u : Heap S} {v : Value} {out : Outcome S Value}

def toObject (ops : Ops S) (h : Heap S) (v : Value) : Option (Outcome S ObjectId) :=
  (Boxing.run ops.box h .valueOf v).map fun r => (r.result,r.heap)

def invoke (ops : Ops S) (i : ObjectId) (h : Heap S) : Option (Outcome S Value) :=
  (ops.conv.get h i isoKey).bind fun found => Outcome.bind found fun fn t =>
    if ops.conv.callable t fn then ops.conv.call t fn (.object i) []
    else some (.typeError,t)

def send (ops : Ops S) (i : ObjectId) (x : Value) (h : Heap S) : Option (Outcome S Value) :=
  if nonfinite x then some (.normal (.primitive .null),h) else invoke ops i h

def convert (ops : Ops S) (i : ObjectId) (h : Heap S) : Option (Outcome S Value) :=
  (Exotic.fromObject ops.conv ops.symbol h i (some .number)).bind fun result =>
    Outcome.bind result (send ops i)

def run (ops : Ops S) (h : Heap S) (self : Value) : Option (Outcome S Value) :=
  (toObject ops h self).bind fun result => Outcome.bind result (convert ops)

inductive Then {A : Type} (first : Outcome S A → Prop)
    (next : A → Heap S → Outcome S Value → Prop) : Outcome S Value → Prop where
  | error : first (.typeError,t) → Then first next (.typeError,t)
  | raises : first (.throwValue e,t) → Then first next (.throwValue e,t)
  | nextStep : first (.normal a,t) → next a t result → Then first next result

theorem then_iff {A : Type} {a : Option (Outcome S A)}
    {k : A → Heap S → Option (Outcome S Value)}
    {first : Outcome S A → Prop} {next : A → Heap S → Outcome S Value → Prop}
    (eq : ∀ r, a = some r ↔ first r)
    (cont : ∀ x t, k x t = some out ↔ next x t out) :
    (a.bind fun r => Outcome.bind r k) = some out ↔ Then first next out := by
  constructor
  · intro ok
    obtain ⟨⟨tag,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    have proof := (eq _).mp hit
    cases tag with
    | typeError => cases rest; exact .error proof
    | throwValue => cases rest; exact .raises proof
    | normal x => exact .nextStep proof ((cont x t).mp rest)
  · intro proof
    cases proof with
    | error first | raises first => rw [(eq _).mpr first]; rfl
    | nextStep first done => rw [(eq _).mpr first]; exact (cont _ _).mpr done

def Boxed (ops : Ops S) (h : Heap S) (v : Value) (out : Outcome S ObjectId) : Prop :=
  ∃ events, Boxing.Executes ops.box h .valueOf v ⟨out.1,out.2,events⟩

theorem toObject_iff {r} : toObject ops h v = some r ↔ Boxed ops h v r := by
  unfold toObject
  constructor
  · intro ok
    cases hit : Boxing.run ops.box h .valueOf v with
    | none => rw [hit] at ok; cases ok
    | some row =>
      rw [hit] at ok
      cases ok
      exact ⟨_,Boxing.run_iff.mp hit⟩
  · rintro ⟨_,exec⟩
    rw [Boxing.run_iff.mpr exec]
    rfl

def Called (ops : Ops S) (i : ObjectId) (fn : Value) (h : Heap S) (out : Outcome S Value) :=
  (ops.conv.callable h fn = true ∧ ops.conv.call h fn (.object i) [] = some out) ∨
  (ops.conv.callable h fn = false ∧ out = (.typeError,h))

def Invoked (ops : Ops S) (i : ObjectId) (h : Heap S) :=
  Then (fun r => ops.conv.get h i isoKey = some r) (Called ops i)

def Sent (ops : Ops S) (i : ObjectId) (x : Value) (h : Heap S) (out : Outcome S Value) :=
  (nonfinite x = true ∧ out = (.normal (.primitive .null),h)) ∨
  (nonfinite x = false ∧ Invoked ops i h out)

def Converted (ops : Ops S) (i : ObjectId) (h : Heap S) :=
  Then (Exotic.FromObject ops.conv ops.symbol h i (some .number)) (Sent ops i)

def Steps (ops : Ops S) (h : Heap S) (self : Value) :=
  Then (Boxed ops h self) (Converted ops)

theorem invoke_iff {i} : invoke ops i h = some out ↔ Invoked ops i h out := by
  apply then_iff (fun _ => Iff.rfl)
  intro fn t
  unfold Called
  cases b : ops.conv.callable t fn with
  | false =>
    constructor
    · intro e; cases e; exact .inr ⟨rfl,rfl⟩
    · rintro (⟨bad,_⟩|⟨_,rfl⟩)
      · cases bad
      · rfl
  | true =>
    constructor
    · exact fun ok => .inl ⟨rfl,ok⟩
    · rintro (⟨_,ok⟩|⟨bad,_⟩)
      · exact ok
      · cases bad

theorem send_iff {i x} : send ops i x h = some out ↔ Sent ops i x h out := by
  unfold send Sent
  cases b : nonfinite x with
  | false =>
    constructor
    · exact fun ok => .inr ⟨rfl,invoke_iff.mp ok⟩
    · rintro (⟨bad,_⟩|⟨_,ok⟩)
      · cases bad
      · exact invoke_iff.mpr ok
  | true =>
    constructor
    · intro ok; cases ok; exact .inl ⟨rfl,rfl⟩
    · rintro (⟨_,rfl⟩|⟨bad,_⟩)
      · rfl
      · cases bad

theorem convert_iff {i} : convert ops i h = some out ↔ Converted ops i h out :=
  then_iff (fun _ => Exotic.fromObject_iff) (fun _ _ => send_iff)

theorem run_iff : run ops h v = some out ↔ Steps ops h v out :=
  then_iff (fun _ => toObject_iff) (fun _ _ => convert_iff)

theorem unique {other} (a : Steps ops h v out) (b : Steps ops h v other) : out = other :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem early (h : Heap S) (nil : v = .undef ∨ v = .primitive .null) :
    ∀ ops, run ops h v = some (.typeError,h) := by
  rcases nil with rfl|rfl <;> exact fun _ => rfl

theorem null_of_nonfinite {i x}
    (conv : Exotic.FromObject ops.conv ops.symbol h i (some .number) (.normal x,u))
    (bad : nonfinite x = true) : run ops h (.object i) = some (.normal (.primitive .null),u) :=
  run_iff.mpr (.nextStep (toObject_iff.mp rfl) (.nextStep conv (.inl ⟨bad,rfl⟩)))

theorem dispatch {i x}
    (conv : Exotic.FromObject ops.conv ops.symbol h i (some .number) (.normal x,u))
    (next : nonfinite x = false) : run ops h (.object i) = invoke ops i u := by
  change convert ops i h = _
  rw [convert,conv.exec]
  change send ops i x u = _
  rw [send,next]
  rfl

end JsProof.Objects.Dates.ToJSON
