import Test262DynamicActiveScript
import Test262DynamicSourceLoad

/-!
The reserved Test262 module source is supplied by the host. Its value
is an opaque object with no then method. No execution of its payload
is needed. The ordinary expression reader still rejects phased calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicSourceObject
open Values (Text)
open DynamicActive (Form Comparison Batch Tasks)
open DynamicSyntax (Tokens)

structure Program where
  duplicate : Bool
  form : Form
  specifier : Text
  deriving Repr

def parse (ts : Tokens) : Option Program := do
  let (duplicate,t) := DynamicSyntax.Read.prelude ts
  let (form,name,t) ← DynamicActive.Read.statement (DynamicDormant.literal "source") t
  guard (DynamicSyntax.Read.endFile t)
  return ⟨duplicate,form,name⟩

def decode (source : String) : Option Program := do
  parse (← DynamicSyntax.tokens false source)

def Reads (strict : Bool) (source : String) (p : Program) : Prop :=
  (DynamicDormant.Request.source p.specifier).Grammar strict ∧
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧
      DynamicSyntax.tokens strict source = some ts ∧ parse ts = some p

theorem decoded {source p} (strict : Bool) (h : decode source = some p) : Reads strict source p := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨DynamicDormant.Request.permitted _ _,ts,DynamicSyntax.tokenized scan,
    (DynamicSyntax.same_tokens strict source).trans scan,read⟩

def issue : DynamicDormant.Host Batch
  | .source name => fun s => some (DynamicActive.submit (.literal name) s)
  | _ => fun _ => none

def Program.allowed (p : Program) (strict : Bool) :=
  p.form.enabled strict && p.form.correct &&
    decide (Modules.Parse.ascii p.specifier = some "<module source>")

def Program.script (p : Program) (strict : Bool) : Option DynamicActive.Snapshot := do
  guard (p.form.enabled strict)
  let ops := DynamicDormant.prelude strict p.duplicate ++ [.evaluate (.source p.specifier)]
  let (env,batch) ← DynamicDormant.execute issue (DynamicDormant.initial strict) {} ops
  let comparisons ← p.form.tests
  guard (comparisons.all Comparison.correct)
  return ⟨env,batch,comparisons,p.form.finish env⟩

def Program.snapshot (p : Program) (strict : Bool) : DynamicActive.Snapshot :=
  let env := {DynamicDormant.environment strict p.duplicate with
    completion := some (.promise 0),entered := [.source p.specifier]}
  ⟨env,(DynamicActive.submit (.literal p.specifier) {}).2,p.form.expected,p.form.completion 0⟩

theorem step (p : Program) (strict : Bool) (h : p.allowed strict = true) :
    p.script strict = some (p.snapshot strict) := by
  simp only [Program.allowed,Bool.and_eq_true_iff] at h
  obtain ⟨⟨enter,ok⟩,_⟩ := h
  unfold Program.script
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · rw [enter]; rfl
  have sent : DynamicDormant.execute issue (DynamicDormant.initial strict) {}
      (DynamicDormant.prelude strict p.duplicate ++ [.evaluate (.source p.specifier)]) =
      some ((p.snapshot strict).declarations,(p.snapshot strict).batch) := by
    rw [DynamicDormant.direct]
    rfl
  refine Objects.Assign.bind_some_iff.mpr ⟨_,sent,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,DynamicActive.with_ok p.form ok,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · rw [DynamicActive.alwaysChecked]; rfl
  obtain ⟨dup,form,name⟩ := p
  cases form <;> rfl

/-- Only this name with no attributes can resolve to the supplied object. -/
def deliver (api : DynamicSource.Host σ) (state : σ) (objectId : Nat)
    (batch : Batch) : Option (Tasks × σ) := do
  let [r] := batch.requests | none
  guard (r.attributes.isEmpty && decide (Modules.Parse.ascii r.name = some "<module source>"))
  let loaded : DynamicSource.Loaded := ⟨{},some (.object objectId)⟩
  let (.fulfill value,next) ← DynamicSource.continueImport api loaded state .source | none
  return (← batch.tasks.settle r.id (.fulfilled value),next)

def resolved (id : Nat) : Tasks :=
  ({} : Tasks).alloc.notify 0 [] (.fulfilled (.object id))

theorem delivers {p : Program} {strict} (ok : p.allowed strict = true)
    (api : DynamicSource.Host σ) (state : σ) (id : Nat) :
    deliver api state id (p.snapshot strict).batch = some (resolved id,state) := by
  have name := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  unfold deliver
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · change guard (true && decide (Modules.Parse.ascii p.specifier = some "<module source>")) = _
    rw [name]; rfl
  rfl

end JsProof.Test262.DynamicSourceObject
