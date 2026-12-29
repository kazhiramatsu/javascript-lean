import Test262ThisForwardFrames

/-!
A Script global binding may capture this or an ordinary fresh object. A wrapper's plain call has an undefined receiver before binding. A top-level this expression always reads the global object. The target function is a sibling, so only its own directive and the Script's strictness affect its mode. Bare assert requires true, while a negated if condition uses ToBoolean.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisForward
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V)
open FunctionThis (initial target enter arrayArgs box global proto wrapperProto)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

inductive Seed where
  | empty | alias | obj
  deriving Lean.ToExpr

structure Scope where
  captured : Option V := none
  other : Option V := none
  heap : Store := initial

def setup : Seed → Scope
  | .empty => {}
  | .alias => {captured := some root}
  | .obj =>
    let (v,s) := FunctionThis.input initial .object
    {other := some v,heap := s}

theorem distinct :
    ∃ i, (setup .obj).other = some (.object i) ∧ Objects.Value.object i ≠ root ∧
      initial.node i = none ∧
      (setup .obj).heap.node i = some {prototype := some (proto .here .object)} :=
  ⟨_,rfl,(by intro eq;cases eq),rfl,rfl⟩

inductive Position where | undef | null | self | alias | obj
  deriving Lean.ToExpr

def value (s : Scope) (self : V) : Position → Option V
  | .undef => some .undef
  | .null => some (.primitive .null)
  | .self => some self
  | .alias => s.captured
  | .obj => s.other

inductive Return where
  | self
  | compare (different : Bool) (against : Position)
  deriving Lean.ToExpr

def Return.eval (s : Scope) (self : V) : Return → Option V
  | .self => some self
  | .compare different against => do
    let yes := GeneratorMeta.strict self (← value s self against)
    pure (flag (if different then !yes else yes))

inductive Site where
  | script
  | declared (directive : Bool)
  | anonymous (directive : Bool)
  deriving Lean.ToExpr

def Site.mode (strict : Bool) : Site → Option Bool
  | .script => none
  | .declared d | .anonymous d => some (strict || d)

def origin (strict : Bool) (site : Site) (h : Store) : Option (V × Store) :=
  match site.mode strict with
  | none => some (root,h)
  | some caller => active caller h .undef

def Site.self (strict : Bool) (site : Site) :=
  if site.mode strict = some true then Objects.Value.undef else root

theorem entered (strict : Bool) (site : Site) (h : Store) :
    origin strict site h = some (site.self strict,h) := by
  rw [origin,Site.self]
  cases site.mode strict with
  | none => rfl
  | some caller => cases caller <;> rfl

structure Request where
  method : Method
  argument : Option Position
  deriving Lean.ToExpr

def supplied (s : Scope) (caller : V) : Request → Option V
  | ⟨.plain,some _⟩ => none
  | ⟨_,none⟩ => some .undef
  | ⟨_,some a⟩ => value s caller a

inductive Probe where
  | checkTrue
  | checkSame (expected : Position)
  | ifFalse
  | ifDifferent (expected : Position)
  deriving Lean.ToExpr

def compare (s : Scope) (v : V) : Probe → Option Bool
  | .checkTrue => some (Properties.same v (flag true))
  | .checkSame p => do pure (Properties.same v (← value s root p))
  | .ifFalse => some (GeneratorMeta.truth v)
  | .ifDifferent p => do pure (GeneratorMeta.strict v (← value s root p))

def accepts (s : Scope) (v : V) : Probe → Prop
  | .checkTrue => v = flag true
  | .checkSame p => ∃ w, value s root p = some w ∧ v = w
  | .ifFalse => GeneratorMeta.truth v = true
  | .ifDifferent p => ∃ w, value s root p = some w ∧ GeneratorMeta.strict v w = true

theorem compare_iff (q : Probe) : compare s v q = some true ↔ accepts s v q := by
  cases q with
  | checkTrue => rw [compare,accepts,Option.some.injEq,Properties.same_iff]
  | ifFalse => rw [compare,accepts,Option.some.injEq]
  | checkSame p =>
    constructor
    · intro ok
      obtain ⟨w,read,yes⟩ := unpack ok
      exact ⟨w,read,(Properties.same_iff ..).mp (Option.some.inj yes)⟩
    · rintro ⟨w,read,eq⟩
      exact repack read (congrArg some ((Properties.same_iff ..).mpr eq))
  | ifDifferent p =>
    constructor
    · intro ok
      obtain ⟨w,read,yes⟩ := unpack ok
      exact ⟨w,read,Option.some.inj yes⟩
    · rintro ⟨w,read,eq⟩
      exact repack read (congrArg some eq)

structure Program where
  seed : Seed
  directive : Bool
  code : Return
  site : Site
  request : Request
  probe : Probe
  deriving Lean.ToExpr

def Program.effective (p : Program) (strict : Bool) := strict || p.directive

end JsProof.Test262.ThisForward
