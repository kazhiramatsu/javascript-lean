import Test262LexicalCaptureObject
import Test262LexicalShadowCell

/-!
The first observation either reads a later outer declaration directly or invokes a previously created function. Both methods use the final memory. The var program makes a third direct observation of x.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalCapture
open ForOf.Lexical (Atom Memory Answer Local load globals)
open LexicalShadow (Two accepted accepted_iff compare compare_iff)
open GeneratorMeta (key)

structure Program where
  input : Input
  expected : Two
  final : Option Atom
  deriving Lean.ToExpr

def matchesEnd (r : Report) (k : Kind) (last : Option Atom) :=
  match k,last with
  | .shared,some value => accepted (load r.final globals) value
  | .shared,none => false
  | _,none => true
  | _,some _ => false

def confirms (p : Program) (h : Memory) :=
  let r := run p.input h
  compare (readFirst r) (r.inner.invoke r.final) p.expected &&
    matchesEnd r p.input.kind p.final

def check (p : Program) := confirms p ⟨.tdz,[]⟩

def Correct (p : Program) :=
  p.expected.first = p.input.result ∧ p.expected.second = p.input.inner ∧
    p.final = if p.input.kind = .shared then some p.input.result else none

theorem last_iff (p : Program) (h : Memory) :
    matchesEnd (run p.input h) p.input.kind p.final = true ↔
    p.final = if p.input.kind = .shared then some p.input.result else none := by
  obtain ⟨⟨k,left,right⟩,e,last⟩ := p
  cases k with
  | late | lexical =>
    cases last with
    | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | some => exact ⟨nofun,nofun⟩
  | shared =>
    cases last with
    | none => exact ⟨nofun,nofun⟩
    | some wanted =>
      change accepted (some (.normal right)) wanted = true ↔ some wanted = some right
      rw [accepted_iff]
      exact ⟨fun h => congrArg some (Answer.normal.inj (Option.some.inj h.symm)),
        fun h => congrArg (fun x => some (Answer.normal x)) (Option.some.inj h.symm)⟩

theorem confirms_iff {p h} : confirms p h = true ↔ Correct p := by
  have obs := (timing p.input h).2.2.2
  unfold confirms
  dsimp only
  rw [Bool.and_eq_true,compare_iff,obs,after_scope,last_iff]
  constructor
  · rintro ⟨⟨x,y⟩,last⟩
    exact ⟨Answer.normal.inj (Option.some.inj x.symm),
      Answer.normal.inj (Option.some.inj y.symm),last⟩
  · rintro ⟨x,y,last⟩
    rw [x,y]
    exact ⟨⟨rfl,rfl⟩,last⟩

structure Observed (p : Program) : Prop where
  calls : ∀ h, confirms p h = true
  result : Correct p
  functionGet : Objects.Get noCall (heap p.input) 0 (key (innerName p.input.kind)) (.object 0) 1
    (.normal (.object 4),heap p.input)
  beforeGet : p.input.kind ≠ .late →
    Objects.Get noCall (heap p.input) 0 (key "probeBefore") (.object 0) 1
      (.normal (.object 3),heap p.input)
  globalGet : p.input.kind = .shared →
    Objects.Get noCall (heap p.input) 0 (key "x") (.object 0) 1
      (.normal p.input.inner,heap p.input)
  later : ∀ h later v,
    let r := run p.input h
    let t := alter r.final later v
    before.invoke t = some (.normal v) ∧
    r.inner.invoke t = some (.normal (if p.input.kind = .shared then v else p.input.inner))

theorem check_iff {p} : check p = true ↔ Observed p := by
  refine ⟨fun h => ?_,fun h => h.calls _⟩
  have ok := confirms_iff.mp h
  exact ⟨fun _ => confirms_iff.mpr ok,ok,inner _,before_probe _,object_x _,changed _⟩

end JsProof.Test262.LexicalCapture
