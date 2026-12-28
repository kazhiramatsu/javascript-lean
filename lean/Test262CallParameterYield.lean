import Test262CallParameterDrive

/-!
The generator encloses an ordinary function whose parameter grammar resets Yield. Non-strict yield there denotes an identifier. The outer generator must run before the observed Script value changes. The paired probes use SameValue specialized to strings, and number identity is used only on non-negative integer literal values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallParameter
open Values (Text Datum)
open ParameterScope (Store Frame Cell Closure Capture parameters variables globals Target
  Region Resolves invoked_iff Ticket Dispatch dispatched deliver)
open GeneratorMeta (unpack repack ascii)
open Defaults (lookup)

namespace Identifier

def valid (strict generator : Bool) := !(strict || generator)

theorem ordinary_only {strict generator} :
    valid strict generator = true ↔ strict = false ∧ generator = false := by
  cases strict <;> cases generator <;> decide

def root (v : Datum) : Store :=
  {global := [("yield",some (.value v)),("paramValue",some (.value .undef))]}

def defaultValue (strict generator : Bool) (s : Store) (actual : Datum) : Option Cell := do
  guard (valid strict generator)
  if actual = .undef then s.read "yield" parameters else pure (.value actual)

def nested (declared : Bool) (s : Store) : Option Store := do
  let f := if declared then Form.decl false else Form.expr false
  let ticket ← f.target.ticket none
  let v ← ticket.input
  let reserved := s.put .parameter "x" none
  let bound ← defaultValue false f.resume reserved v
  let body ← deliver f.target.status false (reserved.put .parameter "x" (some bound))
  let item ← body.read "x" variables
  body.assign "paramValue" variables item

def next (declared request : Bool) (v : Datum) : Option Datum := do
  let s := root v
  let ticket ← (Form.decl true).target.ticket none
  let [] := ticket.args | none
  let calling ← deliver (Form.decl true).target.status request s
  let finalState ← nested declared calling
  let .value value ← finalState.read "paramValue" globals | none
  pure value

theorem unpublished (v : Datum) :
    (root v).read "paramValue" globals = some (.value .undef) ∧
    (root v).read "yield" globals = some (.value v) := ⟨rfl,rfl⟩

theorem forbidden (s : Store) (v : Datum) :
    defaultValue false true s v = none ∧ defaultValue true false s v = none :=
  ⟨rfl,rfl⟩

theorem reads (declared request : Bool) (v : Datum) :
    next declared request v = if request then some v else none := by
  cases declared <;> cases request <;> rfl

theorem next_iff {declared request v result} :
    next declared request v = some result ↔ request = true ∧ result = v := by
  rw [reads]
  cases request with
  | true =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  | false =>
    constructor
    · intro h; cases h
    · intro h; cases h.1

end Identifier

inductive Program where
  | rest (f : Form) (early : Bool) (outer code first last : Text)
  | identifier (declared : Bool) (input expected : Nat)
  deriving Lean.ToExpr

def Observed : Program → Prop
  | .rest f early outer text first last =>
    ∃ out, drive f early outer text = some out ∧
      out.param = .text first ∧ out.last = .text last
  | .identifier declared n expected =>
    Identifier.next declared true (.number (.ofNat n)) = some (.number (.ofNat expected))

def check : Program → Bool
  | .rest f early _ text first last =>
    match evaluate f early text with
    | some v => decide (v = first ∧ v = last)
    | none => false
  | .identifier _ n expected => decide (Values.Number.ofNat n = Values.Number.ofNat expected)

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | rest f early outer text first last =>
    rw [check,Observed]
    constructor
    · intro ok
      cases read : evaluate f early text with
      | none => rw [read] at ok; cases ok
      | some v =>
        rw [read] at ok
        have h : v = first ∧ v = last := of_decide_eq_true ok
        exact ⟨_,drive_iff.mpr ⟨v,read,rfl⟩,congrArg Datum.text h.1,congrArg Datum.text h.2⟩
    · rintro ⟨out,ok,one,two⟩
      obtain ⟨v,parsed,rfl⟩ := drive_iff.mp ok
      rw [parsed]
      exact decide_eq_true ⟨Datum.text.inj one,Datum.text.inj two⟩
  | identifier declared n expected =>
    rw [check,Observed,Identifier.reads]
    constructor
    · intro yes
      rw [of_decide_eq_true yes]
      rfl
    · intro eq
      exact decide_eq_true (Datum.number.inj (Option.some.inj eq))

theorem paired {f early outer text first last}
    (ok : Observed (.rest f early outer text first last)) :
    first = last ∧ ScopeEval.Performed false (interval f early) text
      ⟨⟨"x",some (.text first)⟩,.caller⟩ := by
  obtain ⟨_,ok,a,b⟩ := ok
  obtain ⟨v,parsed,_,x,y,_⟩ := effects ok
  have left := Datum.text.inj (x.symm.trans a)
  have right := Datum.text.inj (y.symm.trans b)
  subst first
  exact ⟨right,parsed⟩

end JsProof.Test262.CallParameter
