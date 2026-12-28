import Test262ArrowShapeProbe

/-!
Script completion carries the fresh arrow itself for the concise-body
lookahead cases. The restricted name and metadata scripts observe only undefined.
Both accessor layouts must produce the same completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowShape
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (fn flag)

inductive Program where
  | result (body : Body)
  | inspections (probes : List Probe)
  | restriction (acts : List Action)
  deriving Repr, Lean.ToExpr

inductive Completion where
  | undefined
  | function (i : ObjectId) (code : Body)
  deriving Repr

def execute (l : Layout) : Program → Option (Completion × Store)
  | .result b =>
    let (i,t) := create (realm l) "" b
    some (.function i b,t)
  | .inspections probes => do
    let u ← series (realm l) probes
    pure (.undefined,u)
  | .restriction acts => do
    let u ← restricted l acts
    pure (.undefined,u)

inductive Runs (l : Layout) : Program → Completion → Store → Prop where
  | result : create (realm l) "" b = (i,t) →
      (realm l).node i = none → Live l t i "" b → t.extra = [] →
      Runs l (.result b) (.function i b) t
  | inspections : Series l (realm l) probes u → Runs l (.inspections probes) .undefined u
  | restriction : Restricted l acts u → Runs l (.restriction acts) .undefined u

theorem executed_iff {l p r u} : execute l p = some (r,u) ↔ Runs l p r u := by
  constructor
  · intro ok
    cases p with
    | result b =>
      have fresh := created (anchored l) "" b
      rw [execute] at ok
      cases allocated : create (realm l) "" b with
      | mk i t =>
        rw [allocated] at fresh ok
        cases Option.some.inj ok
        exact .result allocated fresh.1 fresh.2.1 fresh.2.2
    | inspections probes =>
      obtain ⟨_,done,out⟩ := unpack ok
      cases Option.some.inj out
      exact .inspections ((series_iff (anchored l)).mp done)
    | restriction acts =>
      obtain ⟨_,done,out⟩ := unpack ok
      cases Option.some.inj out
      exact .restriction (restricted_iff.mp done)
  · intro runs
    cases runs with
    | result allocated _ _ _ => rw [execute,allocated]
    | inspections done => exact repack ((series_iff (anchored l)).mpr done) rfl
    | restriction done => exact repack (restricted_iff.mpr done) rfl

theorem Runs.deterministic {l p r u s t} (one : Runs l p r u) (two : Runs l p s t) :
    (r,u) = (s,t) :=
  Option.some.inj ((executed_iff.mpr one).symm.trans (executed_iff.mpr two))

def Effects (p : Program) :=
  ∃ r s t, Runs .shared p r s ∧ Runs .separate p r t

def result : Program → Completion
  | .result b => .function 6 b
  | _ => .undefined

theorem Runs.value {l p r u} (runs : Runs l p r u) : r = ArrowShape.result p := by
  cases runs with
  | result allocation _ _ _ =>
    have pair := congrArg Prod.fst allocation
    exact congrArg (fun i => Completion.function i _) pair.symm
  | _ => rfl

def check (p : Program) := (execute .shared p).isSome && (execute .separate p).isSome

theorem success_iff (l : Layout) (p : Program) :
    (execute l p).isSome = true ↔ ∃ u, Runs l p (result p) u := by
  constructor
  · intro ok
    cases ran : execute l p with
    | none => rw [ran] at ok; cases ok
    | some out =>
      obtain ⟨r,u⟩ := out
      have step := executed_iff.mp ran
      exact ⟨u,step.value ▸ step⟩
  · rintro ⟨u,step⟩
    rw [executed_iff.mpr step]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true,success_iff,success_iff]
  constructor
  · rintro ⟨⟨u,one⟩,⟨v,two⟩⟩
    exact ⟨result p,u,v,one,two⟩
  · rintro ⟨r,u,v,one,two⟩
    cases one.value
    exact ⟨⟨u,one⟩,⟨v,two⟩⟩

theorem result_function {l b r h} (runs : Runs l (.result b) r h) :
    r = .function 6 b ∧ h.node 6 = some (b.node "") ∧ h.extra = [] := by
  cases runs with
  | result allocated _ live empty =>
    cases (show (6,(create (realm l) "" b).2) = _ from allocated)
    exact ⟨rfl,live.target,empty⟩

end JsProof.Test262.ArrowShape
