import ObjectArraySearch

/-! Array.prototype.join, ECMA-262 (2025) §23.1.3.18.
The separator conversion happens exactly once after the length snapshot,
even for an empty collection. The receiver's length is never reread.
Every property is read directly, including holes and inherited getters. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayJoin
open Values

structure Ops (S : Type) where
  base : ArraySearch.Ops S
  text : Heap S → Value → Option (Outcome S Text)

structure Plan where
  source : ObjectId
  length : Nat
  separator : Text

variable {S : Type}

def delimiter (ops : Ops S) (h : Heap S) : Value → Option (Outcome S Text)
  | .primitive .undef => some (.normal [44],h)
  | v => ops.text h v

def measure (ops : Ops S) (h : Heap S) (i : ObjectId) : Option (Outcome S Nat) :=
  (ops.base.get h i Assign.lengthKey).bind fun property =>
    Outcome.bind property fun v t =>
      (ops.base.convert t v).map (Outcome.map ArraySearch.toLength)

def prepare (ops : Ops S) (h : Heap S) (receiver separator : Value) : Option (Outcome S Plan) :=
  (ArraySearch.toObject ops.base h receiver).bind fun boxed =>
    Outcome.bind boxed fun i t =>
      (measure ops t i).bind fun captured =>
        Outcome.bind captured fun len u =>
          (delimiter ops u separator).map (Outcome.map fun sep => ⟨i,len,sep⟩)

def element (ops : Ops S) (h : Heap S) : Value → Option (Outcome S Text)
  | .primitive .undef | .primitive .null => some (.normal [],h)
  | v => ops.text h v

def read (ops : Ops S) (h : Heap S) (i k : Nat) : Option (Outcome S Text) :=
  (ops.base.get h i (Assign.indexKey k)).bind fun property =>
    Outcome.bind property fun v t => element ops t v

-- The execution profile declines an out-of-domain string, including
-- before Get when appending the separator would exceed the limit.
def append (a b : Text) : Option Text :=
  if a.length + b.length ≤ 9007199254740991 then some (a ++ b) else none

def lead (p : Plan) : Nat → Text → Option Text
  | 0,s => some s
  | _+1,s => append s p.separator

def advance (ops : Ops S) (p : Plan) (h : Heap S) (k : Nat) (acc : Text) :
    Option (Outcome S Text) := do
  let front ← lead p k acc
  let observed ← read ops h p.source k
  Outcome.bind observed fun units t => do
    return (.normal (← append front units),t)

variable {ops : Ops S} {h t u w : Heap S} {i k n : Nat} {v receiver separator e : Value}
  {a b text : Text} {p : Plan}

theorem default_separator : delimiter ops h .undef = some (.normal [44],h) := rfl

theorem length_read (actual : ops.base.get h i Assign.lengthKey = some (.normal v,t)) :
    measure ops h i = (ops.base.convert t v).map (Outcome.map ArraySearch.toLength) := by
  rw [measure,actual]; rfl

theorem length_throws (boxed : ArraySearch.toObject ops.base h receiver = some (.normal i,t))
    (bad : ops.base.get t i Assign.lengthKey = some (.throwValue e,u)) :
    prepare ops h receiver separator = some (.throwValue e,u) := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind,measure]
  rw [bad]

theorem before_separator (boxed : ArraySearch.toObject ops.base h receiver = some (.normal i,t))
    (size : measure ops t i = some (.normal n,u)) :
    prepare ops h receiver separator =
      (delimiter ops u separator).map (Outcome.map fun sep => ⟨i,n,sep⟩) := by
  rw [prepare,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [size]

theorem empty_separator_throws
    (boxed : ArraySearch.toObject ops.base h receiver = some (.normal i,t))
    (size : measure ops t i = some (.normal 0,u))
    (bad : delimiter ops u separator = some (.throwValue e,w)) :
    prepare ops h receiver separator = some (.throwValue e,w) := by
  rw [before_separator boxed size,bad]; rfl

theorem snapshot_iff : prepare ops h receiver separator = some (.normal p,w) ↔
    ∃ t u, ArraySearch.toObject ops.base h receiver = some (.normal p.source,t) ∧
      measure ops t p.source = some (.normal p.length,u) ∧
      delimiter ops u separator = some (.normal p.separator,w) := by
  constructor
  · intro ready
    obtain ⟨⟨boxed,t⟩,box,left⟩ := Assign.bind_some_iff.mp ready
    cases boxed with
    | typeError | throwValue => cases left
    | normal i =>
      obtain ⟨⟨size,u⟩,got,right⟩ := Assign.bind_some_iff.mp left
      cases size with
      | typeError | throwValue => cases right
      | normal n =>
        obtain ⟨⟨d,next⟩,sep,equal⟩ := Assign.map_some right
        cases d <;> cases equal
        exact ⟨t,u,box,got,sep⟩
  · rintro ⟨t,u,box,size,converted⟩
    rw [before_separator box size,converted]
    rfl

theorem nullish (nil : v = .undef ∨ v = .primitive .null) :
    element ops h v = some (.normal [],h) := by rcases nil with rfl | rfl <;> rfl

theorem element_read (found : ops.base.get h i (Assign.indexKey k) = some (.normal v,t)) :
    read ops h i k = element ops t v := by rw [read,found]; rfl

theorem getter_throws (bad : ops.base.get h i (Assign.indexKey k) = some (.throwValue e,t)) :
    read ops h i k = some (.throwValue e,t) := by rw [read,bad]; rfl

theorem append_iff : append a b = some text ↔
    a.length + b.length ≤ 9007199254740991 ∧ text = a ++ b := by
  unfold append
  split
  · next ok => exact ⟨fun eq => ⟨ok,(Option.some.inj eq).symm⟩,fun x => congrArg some x.2.symm⟩
  · next no => exact ⟨fun eq => (by cases eq),fun x => False.elim (no x.1)⟩

theorem append_valid (ok : append a b = some text) (left : Text.Valid a) (right : Text.Valid b) :
    Text.Representable text := by
  obtain ⟨size,rfl⟩ := append_iff.mp ok
  exact ⟨Text.valid_append.mpr ⟨left,right⟩,by rw [List.length_append]; exact size⟩

theorem advance_iff : advance ops p h k a = some (.normal b,t) ↔
    ∃ front units, lead p k a = some front ∧
      read ops h p.source k = some (.normal units,t) ∧ append front units = some b := by
  constructor
  · intro ok
    obtain ⟨front,left,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨v,next⟩,found,last⟩ := Assign.bind_some_iff.mp rest
    cases v with
    | typeError | throwValue => cases last
    | normal s =>
      obtain ⟨_,joined,eq⟩ := Assign.bind_some_iff.mp last
      cases eq
      exact ⟨front,s,left,found,joined⟩
  · rintro ⟨front,s,leading,found,joined⟩
    exact Assign.bind_some_iff.mpr ⟨_,leading,Assign.bind_some_iff.mpr
      ⟨_,found,Assign.bind_some_iff.mpr ⟨_,joined,rfl⟩⟩⟩

end JsProof.Objects.ArrayJoin
