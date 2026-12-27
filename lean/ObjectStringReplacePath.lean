import ObjectStringReplaceTrace
import ObjectStringDispatchLaws

/-! ECMA-262 (2025) §§22.1.3.19–20. A missing symbol method enters
the common fallback. Convert receiver, then search argument. Decide
callability in the resulting heap. A noncallable replacement is
converted once, even if there will be no match. A callable replacement
is never itself stringified by this path. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Replacement
open Values (Text)
variable {S : Type}

structure Request where
  mode : Mode
  receiver : Value
  pattern : Value
  replacement : Value
  deriving Repr, Lean.ToExpr

def Request.input (r : Request) : Protocol.Input :=
  ⟨match r.mode with | .once => .replace | .all => .replaceAll,
    r.receiver,r.pattern,r.replacement⟩

def convert (ops : Ops S) (h : Heap S) (v : Value)
    (next : Text → Heap S → Option (Functional.Trace S)) : Option (Functional.Trace S) := do
  let (r,t) ← toText ops h v
  match r with
  | .normal s => next s t
  | .throwValue e => return ⟨.throwValue e,t,[]⟩
  | .typeError => return ⟨.typeError,t,[]⟩

inductive Converted (ops : Ops S) (h : Heap S) (v : Value)
    (next : Text → Heap S → Functional.Trace S → Prop) : Functional.Trace S → Prop where
  | value : Coerced ops h v .string ops.codec.asText (.normal s,t) →
      next s t out → Converted ops h v next out
  | thrown : Coerced ops h v .string ops.codec.asText (.throwValue e,t) →
      Converted ops h v next ⟨.throwValue e,t,[]⟩
  | typeError : Coerced ops h v .string ops.codec.asText (.typeError,t) →
      Converted ops h v next ⟨.typeError,t,[]⟩

variable {ops : Ops S} {h : Heap S} {v : Value} {out : Functional.Trace S}

theorem convert_iff {step : Text → Heap S → Option (Functional.Trace S)}
    {rel : Text → Heap S → Functional.Trace S → Prop}
    (link : ∀ s t, step s t = some out ↔ rel s t out) :
    convert ops h v step = some out ↔ Converted ops h v rel out := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,cast,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal s => exact .value (coerce_iff.mp cast) ((link ..).mp rest)
    | throwValue => cases rest; exact .thrown (coerce_iff.mp cast)
    | typeError => cases rest; exact .typeError (coerce_iff.mp cast)
  · intro proof
    cases proof with
    | value cast tail =>
      rw [convert,toText,coerce_iff.mpr cast]
      exact (link ..).mpr tail
    | thrown cast | typeError cast => rw [convert,toText,coerce_iff.mpr cast]; rfl

def template (m : Mode) (s q d : Text) (h : Heap S) : Option (Functional.Trace S) :=
  let result := applyText m s q d
  if allowed result then some ⟨.normal result,h,[]⟩ else none

def Substituted (m : Mode) (s q d : Text) (h : Heap S) (out : Functional.Trace S) :=
  ∃ result, Replaced m s q d result ∧ Text.Representable result ∧
    out = ⟨.normal result,h,[]⟩

theorem template_iff : template m s q d h = some out ↔ Substituted m s q d h out := by
  constructor
  · intro ok
    rw [template] at ok
    dsimp only at ok
    split at ok
    next valid => cases ok; exact ⟨_,apply_iff.mp rfl,allowed_iff.mp valid,rfl⟩
    next => cases ok
  · rintro ⟨result,built,valid,rfl⟩
    rw [template,apply_iff.mpr built]
    exact ite_eq_left (allowed_iff.mpr valid)

def select (ops : Ops S) (m : Mode) (v : Value) (s q : Text) (h : Heap S) :=
  if ops.conversion.callable h v then Functional.run ops m ⟨v,s,q⟩ h
  else convert ops h v (template m s q)

def Selected (ops : Ops S) (m : Mode) (v : Value) (s q : Text) (h : Heap S) (out : Functional.Trace S) :=
  if ops.conversion.callable h v then Functional.Executed ops m ⟨v,s,q⟩ h out
  else Converted ops h v (Substituted m s q) out

theorem select_iff : select ops m v s q h = some out ↔ Selected ops m v s q h out := by
  rw [select,Selected]
  split
  · exact Functional.run_iff
  · exact convert_iff (fun _ _ => template_iff)

def fallback (ops : Ops S) (r : Request) (h : Heap S) :=
  convert ops h r.receiver fun s t =>
    convert ops t r.pattern (select ops r.mode r.replacement s)

def Fallback (ops : Ops S) (r : Request) (h : Heap S) :=
  Converted ops h r.receiver fun s t =>
    Converted ops t r.pattern (Selected ops r.mode r.replacement s)

theorem fallback_iff : fallback ops r h = some out ↔ Fallback ops r h out :=
  convert_iff fun _ _ => convert_iff fun _ _ => select_iff

def dispatch (ed : Protocol.Edition) (lib : Protocol.Ops S) (r : Request) (h : Heap S) := do
  let (.normal none,t) ← Protocol.run ed lib r.input h | none
  fallback lib.strings r t

def Dispatched (ed : Protocol.Edition) (lib : Protocol.Ops S) (r : Request) (h : Heap S)
    (out : Functional.Trace S) :=
  ∃ t, Protocol.Executed ed lib r.input h (.normal none,t) ∧ Fallback lib.strings r t out

theorem dispatch_iff : dispatch ed lib r h = some out ↔ Dispatched ed lib r h out := by
  constructor
  · intro ok
    obtain ⟨_,ran,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next => exact ⟨_,Protocol.run_iff.mp ran,fallback_iff.mp tail⟩
    next => cases tail
  · rintro ⟨t,ran,done⟩
    rw [dispatch,Protocol.run_iff.mpr ran]
    exact fallback_iff.mpr done

end JsProof.Objects.Strings.Replacement
