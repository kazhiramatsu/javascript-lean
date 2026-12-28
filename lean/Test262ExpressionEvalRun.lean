import Test262ExpressionEvalDirect
import Test262VariableHoistCells

/-!
Both direct calls see the same x. Neither inner expression mutates the global object. Each successful assignment replaces __evaluated, then the corresponding guard performs strict equality on the readback. A final successful false guard returns undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ExpressionEval
open GeneratorMeta (key unpack repack)
open Objects (Object)
open LexicalDynamic (put)

inductive Expected where
  | number (n : Nat)
  | flag (b : Bool)
  deriving Lean.ToExpr

def Expected.result : Expected → Prim
  | .number n => .number (.ofNat n)
  | .flag b => .flag b

structure Probe where
  arg : Argument
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  input : Input
  first : Probe
  second : Probe
  deriving Lean.ToExpr

def initial := VariableHoist.allocate false [key "x",key "__evaluated"]

def state (x : Input) (v : Objects.Value) : Object :=
  {properties := [(key "x",.data x.value true true false),
                  (key "__evaluated",.data v true true false)]}

def begin (x : Input) := put initial (key "x") x.value

theorem entered (x) : begin x = some (state x .undef) := rfl

def after (x : Input) (value : Prim) := state x (.primitive value.datum)

def step (x : Input) (p : Probe) (g : Object) : Option Object := do
  let actual ← direct x p.arg
  let t ← put g (key "__evaluated") (.primitive actual.datum)
  let some (.data (.primitive v) _ _ _) := t.own (key "__evaluated") | none
  guard (Harness.strict v p.expected.result.datum)
  pure t

def Checked (x : Input) (p : Probe) (v : Prim) : Prop :=
  Executes x p.arg v ∧ Harness.strict v.datum p.expected.result.datum = true

theorem step_iff {x p old t} : step x p (state x old) = some t ↔
    ∃ v, Checked x p v ∧ t = after x v := by
  have store (v) : put (state x old) (key "__evaluated") (.primitive v.datum) =
      some (after x v) := rfl
  constructor
  · intro ok
    obtain ⟨v,run,ok⟩ := unpack ok
    obtain ⟨_,saved,ok⟩ := unpack ok
    rw [store v] at saved
    cases saved
    change (do guard (Harness.strict v.datum p.expected.result.datum)
               pure (after x v)) = some t at ok
    obtain ⟨_,agree,ok⟩ := unpack ok
    cases ok
    exact ⟨v,⟨direct_iff.mp run,ScopeEval.allowed agree⟩,rfl⟩
  · rintro ⟨v,⟨run,agree⟩,rfl⟩
    exact repack (direct_iff.mpr run) (repack (store v)
      (repack (x := ()) (by rw [guard,ite_eq_left agree];rfl) rfl))

def run (p : Program) : Option (Objects.Value × Object) := do
  let g ← begin p.input
  let t ← step p.input p.first g
  let last ← step p.input p.second t
  pure (.undef,last)

def Observed (p : Program) : Prop :=
  ∃ a b, Checked p.input p.first a ∧ Checked p.input p.second b ∧
    run p = some (.undef,after p.input b)

def check (p : Program) := (run p).isSome

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    unfold check at ok
    cases eq : run p with
    | none => rw [eq] at ok;cases ok
    | some out =>
      obtain ⟨_,h,eq'⟩ := unpack eq
      rw [entered] at h
      cases h
      obtain ⟨_,first,eq'⟩ := unpack eq'
      obtain ⟨a,one,rfl⟩ := step_iff.mp first
      obtain ⟨_,second,eq'⟩ := unpack eq'
      obtain ⟨b,two,rfl⟩ := step_iff.mp second
      cases eq'
      exact ⟨a,b,one,two,eq⟩
  · rintro ⟨_,_,_,_,eq⟩
    rw [check,eq];rfl

theorem post {p} (ok : Observed p) :
    ∃ g v, run p = some (.undef,g) ∧ g.own (key "x") =
      some (.data p.input.value true true false) ∧ g.own (key "__evaluated") =
      some (.data (.primitive v.datum) true true false) ∧ Checked p.input p.second v := by
  obtain ⟨_,_,_,passed,eq⟩ := ok
  exact ⟨_,_,eq,rfl,rfl,passed⟩

end JsProof.Test262.ExpressionEval
