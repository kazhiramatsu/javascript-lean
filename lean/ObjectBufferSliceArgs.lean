import ObjectBufferSliceSpecies

/-!
ES2025 slice argument order. Coerce the start first, pass its updated state to the end,
then clamp the truncated offsets against the sampled length. An undefined end is absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Slice
open JsProof.Values

/-- Exact binary64 spelling for 4.5 in the admitted fractional grammar. -/
def halfNine := Number.ofBits 0x4012000000000000

theorem exact_half : halfNine.finiteUnits = some (false,9 * 2^1073) := by rfl

theorem half_truncated : ArraySearch.truncate halfNine = .natural 4 := by rfl

theorem minus_half_truncated : ArraySearch.truncate halfNine.negate = .negative 3 := by rfl

structure Hook where
  suffix : Text
  number : Number
  deriving Repr, DecidableEq, Lean.ToExpr

structure Args where
  left : Hook
  right : Hook
  deriving Repr, DecidableEq, Lean.ToExpr

def Hook.object (i : ObjectId) : Object :=
  {properties := [(Conversion.valueOfKey,.fresh (.object i))]}

def basis : Heap Text := ⟨[Hook.object 2,Hook.object 3,{},{}],[]⟩

def hookCall (a : Args) (h : Heap Text) : Value → Value → List Value →
    Option (Outcome Text Value)
  | .object 2,.object 0,[] =>
    some (.normal (.primitive (.number a.left.number)),{h with extra := h.extra ++ a.left.suffix})
  | .object 3,.object 1,[] =>
    some (.normal (.primitive (.number a.right.number)),{h with extra := h.extra ++ a.right.suffix})
  | _,_,_ => none

def argumentOps (a : Args) : Strings.Ops Text where
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none
  conversion := {
    get := fun h id key => get (fun _ _ _ t => (.typeError,t)) h id key (.object id) 2
    callable := fun _ fn => match fn with | .object 2 | .object 3 => true | _ => false
    call := hookCall a }

def convert (a : Args) : Option (Number × Number × Text) := do
  let (.normal x,t) ← Strings.toNumber (argumentOps a) basis (.object 0) | none
  let (.normal y,u) ← Strings.toNumber (argumentOps a) t (.object 1) | none
  return (x,y,u.extra)

theorem convert_order (a : Args) :
    convert a = some (a.left.number,a.right.number,a.left.suffix ++ a.right.suffix) := by rfl

theorem coerced (a : Args) :
    let ops := argumentOps a
    let t := {basis with extra := a.left.suffix}
    let u := {t with extra := a.left.suffix ++ a.right.suffix}
    Strings.Coerced ops basis (.object 0) .number ops.codec.asNumber (.normal a.left.number,t) ∧
    Strings.Coerced ops t (.object 1) .number ops.codec.asNumber (.normal a.right.number,u) :=
  ⟨Strings.coerce_iff.mp rfl,Strings.coerce_iff.mp rfl⟩

inductive Arguments where
  | absent | start (a : Option Number) | pair (a b : Option Number)
  | hooks (a : Args)
  deriving Repr, DecidableEq, Lean.ToExpr

def convertArgs : Arguments → Option (Number × Option Number × Text)
  | .absent => some (.nan,none,[])
  | .start a => some (a.getD .nan,none,[])
  | .pair a b => some (a.getD .nan,b,[])
  | .hooks a => do
    let (x,y,log) ← convert a
    return (x,some y,log)

def plan (len : Nat) (args : Arguments) : Option (Window × Text) := do
  let (x,y,log) ← convertArgs args
  return (interval len x y,log)

theorem plan_bounded {len a w log} (yes : plan len a = some (w,log)) :
    w.first ≤ len ∧ w.count ≤ len - w.first := by
  unfold plan at yes
  cases c : convertArgs a with
  | none => rw [c] at yes; cases yes
  | some p =>
    obtain ⟨x,y,z⟩ := p
    rw [c] at yes
    cases yes
    exact bounded len x y

theorem default_end (n : Nat) (a : Option Number) :
    plan n (.pair a none) = plan n (.start a) := rfl

theorem default_start (n : Nat) : plan n .absent = some (⟨0,n⟩,[]) := by
  change some (interval n .nan none,[]) = _
  rw [complete]

theorem ordered (n : Nat) (a : Args) : plan n (.hooks a) =
    some (interval n a.left.number (some a.right.number),a.left.suffix ++ a.right.suffix) := by
  rfl

end JsProof.Objects.Buffers.Slice
