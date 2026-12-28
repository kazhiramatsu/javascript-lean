import ObjectExoticPrimitive

/-! ToPropertyKey, ECMA-262 2025 §7.1.19. A string hint goes through
the exotic hook first, then the ordinary fallback. Symbols preserve
identity. The only parameter after ToPrimitive is pure rendering of a
non-symbol primitive. Failure to render is an unsupported execution. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Conversion.StringKey
open Values (Datum Text)

abbrev Render := Datum → Option Text

def key (render : Render) : Value → Option Key
  | .symbol sym => some (.symbol sym)
  | .primitive v => (render v).map Key.string
  | .object _ => none

variable {S : Type}

def finish (render : Render) : Outcome S Value → Option (Outcome S Key)
  | (.normal v,h) => (key render v).map fun k => (.normal k,h)
  | (.typeError,h) => some (.typeError,h)
  | (.throwValue e,h) => some (.throwValue e,h)

def run (render : Render) (ops : Operations S) (sym : SymbolId) (h : Heap S) (v : Value) :
    Option (Outcome S Key) :=
  (Exotic.run ops sym h (some .string) v).bind (finish render)

variable {render : Render} {ops : Operations S} {sym : SymbolId} {h t : Heap S}
  {v e : Value} {k : Key} {out : Outcome S Key}

def Converts (render : Render) (ops : Operations S) (sym : SymbolId) (h : Heap S) (v : Value) :
    Outcome S Key → Prop
  | (.normal k,t) => ∃ p, Exotic.Converts ops sym h (some .string) v (.normal p,t) ∧ key render p = some k
  | (.typeError,t) => Exotic.Converts ops sym h (some .string) v (.typeError,t)
  | (.throwValue e,t) => Exotic.Converts ops sym h (some .string) v (.throwValue e,t)

theorem run_iff : run render ops sym h v = some out ↔ Converts render ops sym h v out := by
  unfold run
  constructor
  · intro yes
    cases read : Exotic.run ops sym h (some .string) v with
    | none => rw [read] at yes; cases yes
    | some step =>
      rw [read] at yes
      obtain ⟨r,s⟩ := step
      cases r with
      | normal a =>
        change (key render a).map _ = _ at yes
        cases keyEq : key render a with
        | none => rw [keyEq] at yes; cases yes
        | some b => rw [keyEq] at yes; cases yes; exact ⟨a,Exotic.run_iff.mp read,keyEq⟩
      | typeError | throwValue => cases yes; exact Exotic.run_iff.mp read
  · rintro steps
    obtain ⟨r,s⟩ := out
    cases r with
    | normal k =>
      obtain ⟨p,prim,mk⟩ := steps
      rw [Exotic.run_iff.mpr prim]
      change (key render p).map _ = _
      rw [mk];rfl
    | typeError | throwValue =>
      rw [Exotic.run_iff.mpr steps];rfl

theorem deterministic {other : Outcome S Key}
    (a : Converts render ops sym h v out) (b : Converts render ops sym h v other) : out = other :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem symbol (render : Render) (ops : Operations S) (h : Heap S) (sym i : SymbolId) :
    run render ops sym h (.symbol i) = some (.normal (.symbol i),h) := rfl

theorem type_error : run render ops sym h v = some (.typeError,t) ↔
    Exotic.Converts ops sym h (some .string) v (.typeError,t) := run_iff

theorem thrown : run render ops sym h v = some (.throwValue e,t) ↔
    Exotic.Converts ops sym h (some .string) v (.throwValue e,t) := run_iff

end JsProof.Objects.Conversion.StringKey
