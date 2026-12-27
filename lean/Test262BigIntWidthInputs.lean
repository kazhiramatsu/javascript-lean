import Test262BigIntWidthHooks
import Test262BigIntConversion
import Test262NumberText

/-! Primitive arguments, standard unboxing and the primitive string
of an unmodified empty or singleton array. Ordinary literal objects use
the existing executable [[Get]] and ToPrimitive relations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntWidth
open Objects
open Values (Text Datum)

inductive Input where
  | direct (v : Objects.Value)
  | box (v : Objects.Value)
  | array (entry : Option Datum)
  | object (callbacks : Callbacks)
  deriving Repr, Lean.ToExpr

def decimal (z : Int) : Option Text :=
  let units := NumberText.signed (decide (z < 0)) (NumberText.digits z.natAbs)
  if BigIntText.parse units = some z then some units else none

theorem decimal_read (ok : decimal z = some text) : BigIntText.Literal text z := by
  dsimp only [decimal] at ok
  split at ok
  next verified => cases ok;exact BigIntText.parse_iff.mp verified
  next => cases ok

def joined : Option Datum → Option Text
  | none | some .undef | some .null => some []
  | some (.flag b) => some (if b then [116,114,117,101] else [102,97,108,115,101])
  | some (.text s) => some s
  | some (.number n) => NumberText.render n
  | some (.big z) => decimal z

theorem joined_big (ok : joined (some (.big z)) = some text) :
    BigIntText.Literal text z := decimal_read ok

theorem joined_number (ok : joined (some (.number n)) = some text) :
    NumericText.toNumber text = some (NumberText.canonical n) := NumberText.roundtrip ok

-- The primitive projections expose no object identity. Object(null)
-- and Object(undefined) instead allocate a fresh ordinary object.
def resolve : Input → Option (Sum Objects.Value Callbacks)
  | .box (.primitive .null) | .box (.primitive .undef) => some (.inr {})
  | .direct (.object _) | .box (.object _) => none
  | .direct v | .box v => some (.inl v)
  | .array entry => do return .inl (.primitive (.text (← joined entry)))
  | .object p => some (.inr p)

structure Raw where
  result : Output Objects.Value
  count : Nat
  log : DataViewPrimitive.Log

def prepare (i : Nat) (x : Input) : Option Raw := do
  match ← resolve x with
  | .inl v => return ⟨.ok v,i,[]⟩
  | .inr p =>
    let (answer,t) ← primitive p i
    return ⟨← observe t answer,t.extra.calls,t.extra.log⟩

inductive Prepared (i : Nat) (x : Input) : Raw → Prop where
  | immediate : resolve x = some (.inl v) → Prepared i x ⟨.ok v,i,[]⟩
  | hooks {t : World} : resolve x = some (.inr p) → Conversion p i (answer,t) →
      observe t answer = some r → Prepared i x ⟨r,t.extra.calls,t.extra.log⟩

theorem prepare_iff : prepare i x = some answer ↔ Prepared i x answer := by
  constructor
  · intro ok
    obtain ⟨choice,kind,next⟩ := Assign.bind_some_iff.mp ok
    cases choice with
    | inl => cases next;exact .immediate kind
    | inr =>
      obtain ⟨⟨_,_⟩,ran,next⟩ := Assign.bind_some_iff.mp next
      obtain ⟨_,view,done⟩ := Assign.bind_some_iff.mp next
      cases done;exact .hooks kind (primitive_iff.mp ran) view
  · intro steps
    cases steps with
    | immediate read => rw [prepare,read]; rfl
    | hooks read run view =>
      rw [prepare,read]
      dsimp only [Bind.bind,Option.bind]
      rw [primitive_iff.mpr run]
      dsimp only
      rw [view]; rfl

theorem Prepared.deterministic (a : Prepared i x r) (b : Prepared i x s) : r = s :=
  Option.some.inj ((prepare_iff.mpr a).symm.trans (prepare_iff.mpr b))

end JsProof.Test262.BigIntWidth
