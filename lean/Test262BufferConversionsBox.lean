import ObjectStringConversion
import Test262NumberText
import Test262NumericTextRules
import ObjectBufferLockCopy
import ObjectBufferLockSlice
import Test262GeneratorMetaSyntax

/-!
Ordinary and exotic conversion of each argument. The object is local to a conversion. Its state projection retains the ordered log and exact number hint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

inductive Side where
  | length | start | stop | good | bad
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Method where
  | valueOf | toString | exotic
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Form where
  | direct | value | fallback | exotic
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Trace := List (Side × Method)

def Form.after (f : Form) (side : Side) (s : Trace) :=
  match f with
  | .direct => s
  | .value => s ++ [(side,Method.valueOf)]
  | .fallback => (s ++ [(side,Method.valueOf)]) ++ [(side,Method.toString)]
  | .exotic => s ++ [(side,Method.exotic)]

def Form.receiver (f : Form) (raw : Objects.Value) : Objects.Value :=
  match f with
  | .direct => raw
  | _ => .object 0

def Form.heap (f : Form) (s : Trace) : Heap Trace :=
  let extra : List (Key × Descriptor) :=
    if f = .exotic then [(.symbol 0,.fresh (.object 3))] else []
  let table := (Conversion.valueOfKey,Descriptor.fresh (.object 1)) ::
    (Conversion.toStringKey,.fresh (.object 2)) :: extra
  ⟨[{properties := table},{},{},{},{},{}],s⟩

def codec : Strings.Codec :=
  ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩

def called (f : Form) (side : Side) (raw : Objects.Value)
    (h : Heap Trace) : Objects.Value → Objects.Value → List Objects.Value →
    Option (Objects.Outcome Trace Objects.Value)
  | .object 1,.object 0,[] =>
    some (.normal (if f = .value then raw else .object 4),
      {h with extra := h.extra ++ [(side,.valueOf)]})
  | .object 2,.object 0,[] =>
    some (.normal (if f = .fallback then raw else .object 4),
      {h with extra := h.extra ++ [(side,.toString)]})
  | .object 3,.object 0,[.primitive (.text [110,117,109,98,101,114])] =>
    some (.normal raw,{h with extra := h.extra ++ [(side,.exotic)]})
  | _,_,_ => none

def ops (f : Form) (side : Side) (raw : Objects.Value) : Strings.Ops Trace where
  codec
  toPrimitive := 0
  isRegExp := fun _ _ => none
  conversion := {
    get := fun h id key => get (fun _ _ _ t => (.typeError,t)) h id key (.object id) 2
    callable := fun _ fn => match fn with
      | .object 1 | .object 2 | .object 3 => true
      | _ => false
    call := called f side raw }

def numeric (f : Form) (side : Side) (raw : Objects.Value) (s : Trace) :=
  Strings.toNumber (ops f side raw) (f.heap s) (f.receiver raw)

theorem primitive (f : Form) (side : Side) (s : Trace)
    (raw : Objects.Value) (allowed : Conversion.candidate raw = some raw) :
    Conversion.Exotic.Converts (ops f side raw).conversion 0 (f.heap s)
      (some .number) (f.receiver raw) (.normal raw,f.heap (f.after side s)) := by
  apply Conversion.Exotic.run_iff.mp
  cases raw with
  | primitive d => cases f <;> rfl
  | symbol i => cases f <;> rfl
  | object => cases allowed

theorem converted (f : Form) (side : Side) (s : Trace)
    (raw : Objects.Value) (allowed : Conversion.candidate raw = some raw)
    (step : codec.asNumber raw = some out) :
    numeric f side raw s = some (out,f.heap (f.after side s)) :=
  Strings.coerce_iff.mpr (.value (primitive f side s raw allowed) step)

theorem exhausted (f : Form) (side : Side) (s : Trace)
    (bad : f = .fallback ∨ f = .exotic) :
    numeric f side (.object 4) s = some (.typeError,f.heap (f.after side s)) := by
  cases bad <;> subst f <;> rfl

/-- The throwing valueOf has no calls-array write. Its toString method
is a normal string constant used by formatSimpleValue in the harness. -/
def throwing : Strings.Ops Trace :=
  let a := ops .value .bad .undef
  {a with conversion := {a.conversion with call := fun h fn self args =>
    match fn,self,args with
    | .object 1,.object 0,[] => some (.throwValue (.object 5),h)
    | .object 2,.object 0,[] =>
      some (.normal (.primitive (.text (GeneratorMeta.ascii "{ valueOf: throwError }"))),h)
    | _,_,_ => none }}

theorem thrown (s : Trace) :
    Strings.toNumber throwing (Form.value.heap s) (.object 0) =
      some (.throwValue (.object 5),Form.value.heap s) ∧
    Strings.toText throwing (Form.value.heap s) (.object 0) =
      some (.normal (GeneratorMeta.ascii "{ valueOf: throwError }"),Form.value.heap s) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.BufferConversions
