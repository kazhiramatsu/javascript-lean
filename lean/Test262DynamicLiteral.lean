import Test262DynamicActiveScript


/-!
A phased ImportCall returns a new promise to its caller. The precise
phase is retained in the trace. Subsequent source and deferred namespace
responses have distinct loaders and proofs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicLiteral
open Values (Text)
open DynamicActive (Form Comparison Batch Tasks)
open DynamicSyntax (Tokens)

inductive Phase where
  | source | deferred

def Phase.keyword : Phase → String
  | .source => "source"
  | .deferred => "defer"

def Phase.request : Phase → Text → DynamicDormant.Request
  | .source => .source
  | .deferred => .deferred

def Phase.admits : Phase → Text → Bool
  | .source => fun s => decide (Modules.Parse.ascii s = some "<module source>")
  | .deferred => fun _ => true

structure Program (phase : Phase) where
  duplicate : Bool
  form : Form
  specifier : Text
  deriving Repr

def parse (phase : Phase) (ts : Tokens) : Option (Program phase) := do
  let (duplicate,t) := DynamicSyntax.Read.prelude ts
  let (form,name,t) ← DynamicActive.Read.statement (DynamicDormant.literal phase.keyword) t
  guard (DynamicSyntax.Read.endFile t)
  return ⟨duplicate,form,name⟩

def decode (phase : Phase) (source : String) : Option (Program phase) := do
  parse phase (← DynamicSyntax.tokens false source)

def Reads (phase : Phase) (strict : Bool) (source : String) (p : Program phase) : Prop :=
  (phase.request p.specifier).Grammar strict ∧
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧
      DynamicSyntax.tokens strict source = some ts ∧ parse phase ts = some p

variable {phase : Phase}

theorem decoded {source p} (strict : Bool) (h : decode phase source = some p) : Reads phase strict source p := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨DynamicDormant.Request.permitted _ _,ts,DynamicSyntax.tokenized scan,
    (DynamicSyntax.same_tokens strict source).trans scan,read⟩

def issue : DynamicDormant.Host Batch
  | .source name | .deferred name => fun s => some (DynamicActive.submit (.literal name) s)
  | _ => fun _ => none

def Program.allowed (p : Program phase) (strict : Bool) :=
  p.form.enabled strict && p.form.correct &&
    phase.admits p.specifier

def Program.script (p : Program phase) (strict : Bool) : Option DynamicActive.Snapshot := do
  guard (p.form.enabled strict)
  let ops := DynamicDormant.prelude strict p.duplicate ++ [.evaluate (phase.request p.specifier)]
  let (env,batch) ← DynamicDormant.execute issue (DynamicDormant.initial strict) {} ops
  let comparisons ← p.form.tests
  guard (comparisons.all Comparison.correct)
  return ⟨env,batch,comparisons,p.form.finish env⟩

def Program.snapshot (p : Program phase) (strict : Bool) : DynamicActive.Snapshot :=
  let env := {DynamicDormant.environment strict p.duplicate with
    completion := some (.promise 0),entered := [phase.request p.specifier]}
  ⟨env,(DynamicActive.submit (.literal p.specifier) {}).2,p.form.expected,p.form.completion 0⟩

theorem step (p : Program phase) (strict : Bool) (h : p.allowed strict = true) :
    p.script strict = some (p.snapshot strict) := by
  simp only [Program.allowed,Bool.and_eq_true_iff] at h
  obtain ⟨⟨enter,ok⟩,_⟩ := h
  unfold Program.script
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · rw [enter]; rfl
  have sent : DynamicDormant.execute issue (DynamicDormant.initial strict) {}
      (DynamicDormant.prelude strict p.duplicate ++ [.evaluate (phase.request p.specifier)]) =
      some ((p.snapshot strict).declarations,(p.snapshot strict).batch) := by
    rw [DynamicDormant.direct]
    cases phase <;> rfl
  refine Objects.Assign.bind_some_iff.mpr ⟨_,sent,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,DynamicActive.with_ok p.form ok,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · rw [DynamicActive.alwaysChecked]; rfl
  obtain ⟨dup,form,name⟩ := p
  cases phase <;> cases form <;> rfl

end JsProof.Test262.DynamicLiteral
