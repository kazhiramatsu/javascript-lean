import Test262TryScopeClosure

/-!
Variable instantiation precedes initializers. A thrown payload reaches a fresh parameter environment. The catch block opens only after parameter initialization. Effects of expression statements are retained while their unobserved normal values are projected away. Final harness reads use the original global chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryScope
open ParameterScope (Store globals variables)
open GeneratorMeta (unpack repack)

structure Program where
  destinations : List String
  globalLex : Bool
  before : List Effect
  attempt : List Effect
  thrown : Payload
  pattern : Pattern
  blockLex : Bool
  block : List Effect
  outside : List Effect
  first : Probe
  rest : List Probe
  deriving Lean.ToExpr

def hoist : List String → Store → Store
  | [],s => s
  | name::names,s => hoist names (s.put .global name (some (.value .undef)))

def Program.initial (p : Program) : Store :=
  let s := hoist p.destinations {}
  s.put .global "x" (if p.globalLex then none else some (.value .undef))

def Program.openBlock (p : Program) (s : Store) : Store :=
  if p.blockLex then s.put .variable "x" none else s

def Program.begin (p : Program) : TryFlow.Action Store Payload := fun s => do
  let t ← applyAll globals p.attempt s
  pure (.thrown p.thrown,t)

def Program.handler (p : Program) : TryFlow.Handler Store Payload := fun x s => do
  let u ← enter s p.pattern x
  let v ← applyAll variables p.block (p.openBlock u)
  pure (.normal none,v)

def Program.run (p : Program) : Option Store := do
  let s ← applyAll globals p.before p.initial
  let (_,v) ← TryFlow.run .undef p.begin (some p.handler) none s
  applyAll globals p.outside v

def Program.Executed (p : Program) (t : Store) :=
  ∃ s a u v, Effects globals p.before p.initial s ∧
    Effects globals p.attempt s a ∧ enter a p.pattern p.thrown = some u ∧
    Effects variables p.block (p.openBlock u) v ∧ Effects globals p.outside v t

theorem Program.Executed.flow {p : Program} {t} (ok : p.Executed t) :
    ∃ s v, Effects globals p.before p.initial s ∧
      TryFlow.Execution .undef p.begin (some p.handler) none s (.normal (some .undef),v) ∧
      Effects globals p.outside v t := by
  obtain ⟨s,a,u,v,first,tried,caught,done,last⟩ := ok
  have start : p.begin s = some (.thrown p.thrown,a) :=
    repack (apply_iff.mpr tried) rfl
  have finish : p.handler p.thrown a = some (.normal none,v) :=
    repack caught (repack (apply_iff.mpr done) rfl)
  exact ⟨s,v,first,TryFlow.caught (k := p.handler) start finish,last⟩

theorem run_iff {p : Program} {t} : p.run = some t ↔ p.Executed t := by
  constructor
  · intro ok
    obtain ⟨s,first,ok⟩ := unpack ok
    obtain ⟨⟨_,v⟩,ran,last⟩ := unpack ok
    have run := TryFlow.run_iff.mp ran
    obtain ⟨_,_,hit,_⟩ := run
    obtain ⟨a,tried,eq⟩ := unpack hit
    have start : p.begin s = some (.thrown p.thrown,a) := repack tried rfl
    obtain ⟨_,body,out⟩ := (TryFlow.caught_iff start).mp (TryFlow.run_iff.mp ran)
    obtain ⟨u,entered,body⟩ := unpack body
    obtain ⟨_,done,result⟩ := unpack body
    cases result
    cases out
    exact ⟨_,_,u,_,apply_iff.mp first,apply_iff.mp tried,entered,
      apply_iff.mp done,apply_iff.mp last⟩
  · intro ok
    obtain ⟨_,_,first,ran,last⟩ := ok.flow
    exact repack (apply_iff.mpr first) (repack (TryFlow.run_iff.mpr ran) (apply_iff.mpr last))

def usesClosure : List Probe → Bool
  | [] => false
  | ⟨.call _,_⟩ :: _ => true
  | _ :: ps => usesClosure ps

def check (p : Program) :=
  match p.run with
  | none => false
  | some t => usesClosure (p.first :: p.rest) && verify t (p.first :: p.rest)

def Observed (p : Program) : Prop :=
  ∃ t, p.Executed t ∧ usesClosure (p.first :: p.rest) = true ∧
    ∀ q ∈ p.first :: p.rest, Origin.Read t q.key q.expected

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro ok
    unfold check at ok
    cases eq : p.run with
    | none => rw [eq] at ok;cases ok
    | some t =>
      rw [eq] at ok
      dsimp only at ok
      rw [Bool.and_eq_true,verify_iff] at ok
      exact ⟨t,run_iff.mp eq,ok⟩
  · rintro ⟨_,ok,used,reads⟩
    rw [check,run_iff.mpr ok]
    dsimp only
    rw [used,verify_iff.mpr reads]
    rfl

end JsProof.Test262.TryScope
