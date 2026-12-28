import Test262ArrowBindingsObserve

/-!
ECMA-262 (2025), ScriptEvaluation. The two syntaxes use different lifetimes:
one named closure reused by all queries, or a fresh anonymous closure per call.
Strictness filters legal parameter names and cannot alter the projections read here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowBindings
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open Objects.Iteration

structure Immediate where
  definition : Definition
  call : Call
  expected : Datum
  deriving Repr, Lean.ToExpr

inductive Program where
  | declared (name : String) (d : Definition) (probes : List Probe)
  | sequence (expressions : List Immediate)
  deriving Repr, Lean.ToExpr

def restricted (name : String) :=
  name == "arguments" || name == "eval" || name == "yield"

def Params.restricted : Params → Bool
  | .empty => false
  | .one x | .field x _ | .fallback x _ => ArrowBindings.restricted x
  | .pair x y => ArrowBindings.restricted x || ArrowBindings.restricted y
  | .rest hd x => hd.any ArrowBindings.restricted || ArrowBindings.restricted x

def Program.mode : Program → Mode
  | .declared _ d _ => if d.params.restricted then .sloppy else .both
  | .sequence xs => if xs.any (fun x => x.definition.params.restricted) then .sloppy else .both

def Immediate.probe (a : Immediate) : Probe := ⟨.call a.call,a.expected⟩

def sequence (h : Store) : List Immediate → Option Store
  | [] => some h
  | a::as => do
    let (c,t) := create h a.definition "" []
    let u ← runProbe c t a.probe
    sequence u as

inductive Sequence : Store → List Immediate → Store → Prop where
  | nil : Sequence h [] h
  | cons {a : Immediate} : create h a.definition "" [] = (c,t) →
      Observed c t (.call a.call) (.primitive a.expected) u →
      Sequence u rest z → Sequence h (a::rest) z

theorem immediate_probe {a : Immediate} {c h u}
    (ok : Observed c h (.call a.call) (.primitive a.expected) u) :
    runProbe c h a.probe = some u := probe_iff.mpr ok

theorem sequence_iff {h ps u} : sequence h ps = some u ↔ Sequence h ps u := by
  constructor
  · induction ps generalizing h with
    | nil => intro ok; cases ok; exact .nil
    | cons q qs ih =>
      intro ok
      rw [sequence] at ok
      cases created : create h q.definition "" [] with
      | mk c t =>
        rw [created] at ok
        obtain ⟨_,seen,next⟩ := unpack ok
        exact .cons created (probe_iff.mp seen) (ih next)
  · intro step
    induction step with
    | nil => rfl
    | cons created seen _ ih =>
      rw [sequence,created]
      exact repack (immediate_probe seen) ih

def execute : Program → Option Store
  | .declared name d probes => do
    let state ← install initial name d
    series state.closure state.heap probes
  | .sequence expressions => sequence initial expressions

inductive Runs : Program → Store → Prop where
  | declared {w : Installed} : install initial name d = some w →
      Series w.closure w.heap probes u → Runs (.declared name d probes) u
  | sequence : Sequence initial expressions u → Runs (.sequence expressions) u

theorem execute_iff {p u} : execute p = some u ↔ Runs p u := by
  constructor
  · intro ok
    cases p with
    | declared name d probes =>
      obtain ⟨w,created,after⟩ := unpack ok
      exact .declared created (series_iff.mp after)
    | sequence _ => exact .sequence (sequence_iff.mp ok)
  · intro step
    cases step with
    | declared created after => exact repack created (series_iff.mpr after)
    | sequence steps => exact sequence_iff.mpr steps

def check (p : Program) := (execute p).isSome

theorem check_iff {p} : check p = true ↔ ∃ h, Runs p h := by
  constructor
  · intro ok
    rw [check] at ok
    cases step : execute p with
    | none => rw [step] at ok; cases ok
    | some t => exact ⟨t,execute_iff.mp step⟩
  · rintro ⟨t,step⟩
    rw [check,execute_iff.mpr step]; rfl

theorem Runs.unique {p h t} (a : Runs p h) (b : Runs p t) : h = t :=
  Option.some.inj ((execute_iff.mpr a).symm.trans (execute_iff.mpr b))

theorem Runs.declaration {name d probes u}
    (steps : Runs (.declared name d probes) u) :
    ∃ c t g, c.code = d ∧ c.outer = [] ∧ initial.node c.pointer = none ∧
      t.node c.pointer = some (d.node name) ∧
      Object.own g (key name) = some (.data (.object c.pointer) true true false) ∧
      VariableGlobal.value g (.name name) = some (.object c.pointer) ∧ Series c t probes u := by
  cases steps with
  | declared made series =>
    obtain ⟨code,outer,fresh,node,slot,read,_⟩ := published made
    exact ⟨_,_,_,code,outer,fresh,node,slot,read,series⟩

theorem Runs.zero_calls {name d u} (steps : Runs (.declared name d []) u) :
    u = (create initial d name []).2 ∧
    u.node (create initial d name []).1.pointer = some (d.node name) := by
  have ok := execute_iff.mpr steps
  rw [execute,installed] at ok
  cases Option.some.inj ok
  exact ⟨rfl,initial.node_allocate (d.node name)⟩

end JsProof.Test262.ArrowBindings
