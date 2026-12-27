import Test262WrapperPrepare

/-! The ordinary getter reads a mutable provider binding. Counting the
getter is independent from calling the returned method. A replacement
throw-only function does not execute the previous counter increment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers
open Objects
abbrev Answer := Objects.Completion Objects.Value
abbrev Reply := Outcome Store Objects.Value

def supplied (h : World) (f : Field) : Reply :=
  (.normal ((provider h f).returned f),record h (.increment (.gets f)))

def getter : Calls Store := fun id _ _ h =>
  if id = Field.valueOf.getter then supplied h .valueOf
  else if id = Field.toString.getter then supplied h .toString
  else (.typeError,h)

theorem reads_current (h : World) (f : Field) (b : Body) (this : Objects.Value) :
    getter f.getter this [] (replace h f b) =
      (.normal (b.returned f),record (replace h f b) (.increment (.gets f))) := by
  cases f <;> rfl

def safe (h : World) := decide (h.extra.log.length < 9007199254740991)

theorem increment_safe (h : World) (k : Counter) (ok : safe h = true) :
    count k h.extra.log + 1 ≤ 2^53 := by
  have low := Nat.lt_of_le_of_lt (count_le k h.extra.log) (of_decide_eq_true ok)
  exact Nat.le_trans low (by decide)

def read (h : World) (i : ObjectId) (k : Key) : Option Reply :=
  if safe h then Objects.get getter (record h (.read k)) i k (.object i) 3 else none

theorem read_iff : read h i k = some out ↔ safe h = true ∧
    Get getter (record h (.read k)) i k (.object i) 3 out := by
  rw [read,get_iff]
  split
  next yes => exact ⟨fun done => ⟨yes,done⟩,And.right⟩
  next no => exact ⟨fun done => (by cases done),fun steps => False.elim (no steps.1)⟩

def original (x : Subject) (i : ObjectId) : Field → Objects.Value
  | .toString => .primitive (.text x.text)
  | .valueOf => x.value i

theorem bigint_value (z : Int) (i : ObjectId) :
    BigIntMethod.Called (.boxed .current (.primitive (.big z))) .valueOf (.direct .undef)
      (.value (.big z)) ∧ original (.bigint z) i .valueOf = .primitive (.big z) :=
  ⟨.value .data,rfl⟩

theorem bigint_text (z : Int) (i : ObjectId) :
    BigIntMethod.Called (.boxed .current (.primitive (.big z))) .toString (.direct .undef)
      (.value (.text (Subject.bigint z).text)) ∧
    original (.bigint z) i .toString = .primitive (.text (Subject.bigint z).text) :=
  ⟨BigIntMethod.invoke_iff.mp rfl,rfl⟩

theorem symbol_text (p : Symbols.Pool) (i : SymbolId) {d : Option Values.Text}
    (actual : Symbols.description p i = d) :
    SymbolPrototype.call p (SymbolPrototype.withBox i) .toString
      (.object SymbolPrototype.wrapperId) [] =
      .normal (.primitive (.text (SymbolPrototype.descriptive d))) := by
  rw [SymbolPrototype.call_ok (.boxed (SymbolPrototype.slots i).1),SymbolPrototype.response,actual]

-- In the captured BigInt methods .call(this) receives exactly the
-- wrapper on which OrdinaryToPrimitive found the replacement method.
def custom (h : World) (f : Field) (i : ObjectId) (x : Subject) : Body → Option Reply
  | .value v => some (.normal (.primitive v),record h (.increment (.calls f)))
  | .append tail => do
    guard (x.family = .bigint ∧ f = .toString)
    let called := record (record h (.increment (.calls f))) (.invoked (f.original x.family))
    let .primitive (.text text) := original x i f | none
    return (.normal (.primitive (.text (text ++ tail))),called)
  | .scale n => do
    guard (x.family = .bigint ∧ f = .valueOf)
    let called := record (record h (.increment (.calls f))) (.invoked (f.original x.family))
    let .primitive (.big z) := original x i f | none
    return (.normal (.primitive (.big (z*n))),called)
  | .fail => some (.throwValue (.object failureId),h)
  | _ => none

theorem thrown (h : World) (f : Field) (i : ObjectId) (x : Subject) :
    custom h f i x .fail = some (.throwValue (.object failureId),h) := rfl

def dispatch (h : World) (x : Subject) (i id : ObjectId) (args : List Objects.Value) :
    Option Reply := do
  let t := record h (.invoked id)
  if id = SymbolPrototype.Member.toPrimitive.id then
    guard (x.family = .symbol)
    return (.normal (x.value i),t)
  guard args.isEmpty
  if id = Field.valueOf.original x.family then return (.normal (original x i .valueOf),t)
  if id = Field.toString.original x.family then return (.normal (original x i .toString),t)
  if (provider h .valueOf).returned .valueOf = .object id then
    return ← custom t .valueOf i x (provider h .valueOf)
  if (provider h .toString).returned .toString = .object id then
    return ← custom t .toString i x (provider h .toString)
  none

-- The only object-valued candidates at the selected property keys
-- are method functions. Dispatch additionally checks their identity.
def callable (_h : World) : Objects.Value → Bool
  | .object id => decide (id = SymbolPrototype.Member.toPrimitive.id ∨
      id = Field.valueOf.original .bigint ∨ id = Field.toString.original .bigint ∨
      id = Field.valueOf.original .symbol ∨ id = Field.toString.original .symbol ∨
      id = Field.valueOf.fn ∨ id = Field.toString.fn ∨
      id = Field.valueOf.thrower ∨ id = Field.toString.thrower)
  | _ => false

def call (h : World) (fn this : Objects.Value) (args : List Objects.Value) :
    Option Reply := do
  let .object id := fn | none
  let (i,x) ← h.extra.active
  if safe h ∧ this = .object i then dispatch h x i id args else none

theorem call_receiver (ok : call h fn this args = some out) :
    ∃ i id x, safe h = true ∧ h.extra.active = some (i,x) ∧ fn = .object id ∧
      this = .object i ∧ dispatch h x i id args = some out := by
  cases fn with
  | object id =>
    rw [call] at ok
    obtain ⟨⟨i,x⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
    dsimp only at last
    split at last
    next precise => exact ⟨i,id,x,precise.1,hit,rfl,precise.2,last⟩
    next => cases last
  | _ => cases ok

def ops : Conversion.Operations Store := ⟨read,callable,call⟩

end JsProof.Test262.Wrappers
