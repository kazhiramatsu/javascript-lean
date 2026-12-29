import ObjectToDescriptor

/-! ECMA-262 2025 §6.2.6.5 with observable, separate HasProperty
and Get operations. Both operations may throw and change the heap.
An ordinary receiver specializes to the existing lookup conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Properties.Dynamic
variable {S : Type}

structure Ops (S : Type) where
  base : Hooks S
  has : Heap S → ObjectId → Key → Option (Outcome S Bool)
  get : Heap S → ObjectId → Key → Option (Outcome S Value)

def fetch (ops : Ops S) (i : ObjectId) (h : Heap S) (d : Fields) (f : Field) :
    Option (Outcome S Fields) :=
  match ops.has h i f.key with
  | none => none
  | some (.normal false,t) => some (.normal d,t)
  | some (.normal true,t) => (ops.get t i f.key).map (consume ops.base d f)
  | some (.typeError,t) => some (.typeError,t)
  | some (.throwValue e,t) => some (.throwValue e,t)

inductive Fetch (ops : Ops S) (i : ObjectId) (h : Heap S) (d : Fields) (f : Field) :
    Outcome S Fields → Prop where
  | absent : ops.has h i f.key = some (.normal false,t) → Fetch ops i h d f (.normal d,t)
  | present : ops.has h i f.key = some (.normal true,t) → ops.get t i f.key = some reply →
      Fetch ops i h d f (consume ops.base d f reply)
  | invalid : ops.has h i f.key = some (.typeError,t) → Fetch ops i h d f (.typeError,t)
  | abrupt : ops.has h i f.key = some (.throwValue e,t) → Fetch ops i h d f (.throwValue e,t)

def convert (ops : Ops S) (i : ObjectId) (h : Heap S) (d : Fields) :
    List Field → Option (Outcome S Fields)
  | [] => some (finish d h)
  | f :: fs =>
    match fetch ops i h d f with
    | none => none
    | some (.normal next,t) => convert ops i t next fs
    | some (.typeError,t) => some (.typeError,t)
    | some (.throwValue x,t) => some (.throwValue x,t)

inductive Converts (ops : Ops S) (i : ObjectId) :
    Heap S → Fields → List Field → Outcome S Fields → Prop where
  | done : Converts ops i h d [] (finish d h)
  | next : Fetch ops i h d f (.normal next,t) → Converts ops i t next fs out →
      Converts ops i h d (f :: fs) out
  | invalid : Fetch ops i h d f (.typeError,t) → Converts ops i h d (f :: fs) (.typeError,t)
  | abrupt : Fetch ops i h d f (.throwValue e,t) →
      Converts ops i h d (f :: fs) (.throwValue e,t)

variable {ops : Ops S} {i fuel : Nat} {h : Heap S} {d : Fields} {f : Field}
  {fs : List Field} {out : Outcome S Fields}

theorem fetch_iff : fetch ops i h d f = some out ↔ Fetch ops i h d f out := by
  constructor
  · unfold fetch
    cases a : ops.has h i f.key with
    | none => intro eq; cases eq
    | some reply =>
      obtain ⟨status,t⟩ := reply
      cases status with
      | throwValue => intro eq; cases eq; exact .abrupt a
      | typeError => intro eq; cases eq; exact .invalid a
      | normal found =>
        cases found with
        | false => intro eq; cases eq; exact .absent a
        | true =>
          dsimp only
          cases b : ops.get t i f.key with
          | none => intro eq; cases eq
          | some reply => intro eq; cases eq; exact .present a b
  · intro ok
    cases ok with
    | absent test | invalid test | abrupt test => rw [fetch,test]
    | present test read => rw [fetch,test]; dsimp only; rw [read]; rfl

theorem convert_iff :
    convert ops i h d fs = some out ↔ Converts ops i h d fs out := by
  constructor
  · induction fs generalizing h d with
    | nil => intro e; cases e; exact .done
    | cons f fs ih =>
      rw [convert]
      cases r : fetch ops i h d f with
      | none => intro e; cases e
      | some reply =>
        obtain ⟨status,t⟩ := reply
        cases status with
        | normal next => intro e; exact .next (fetch_iff.mp r) (ih e)
        | typeError => intro e; cases e; exact .invalid (fetch_iff.mp r)
        | throwValue x => intro e; cases e; exact .abrupt (fetch_iff.mp r)
  · intro ok
    induction ok with
    | done => rfl
    | next step _ ih => rw [convert,fetch_iff.mpr step]; exact ih
    | invalid step | abrupt step => rw [convert,fetch_iff.mpr step]

def ordinary (hooks : Hooks S) (fuel : Nat) : Ops S where
  base := hooks
  has h i k := (search h i k fuel).map fun result => (.normal result.isSome,h)
  get h i k := Objects.get hooks.call h i k (.object i) fuel

theorem ordinary_fetch (hooks : Hooks S) :
    fetch (ordinary hooks fuel) i h d f = Properties.fetch hooks i fuel h d f := by
  rw [fetch,Properties.fetch]
  dsimp only [ordinary,Objects.get]
  cases found : search h i f.key fuel with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some x =>
      dsimp only [Option.map,Option.isSome]
      rw [found]

theorem ordinary_convert (hooks : Hooks S) :
    convert (ordinary hooks fuel) i h d fs = Properties.convert hooks i fuel h d fs := by
  induction fs generalizing h d with
  | nil => rfl
  | cons f fs ih =>
    rw [convert,Properties.convert,ordinary_fetch]
    cases Properties.fetch hooks i fuel h d f with
    | none => rfl
    | some reply =>
      obtain ⟨status,t⟩ := reply
      cases status with
      | normal => exact ih
      | _ => rfl

end JsProof.Objects.Properties.Dynamic
