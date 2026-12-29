import Test262DynamicSource

/-!
The deferred call has its own grammar. When converting the specifier
throws, no loader or namespace is reached. The caller still receives
a rejected promise and must handle it in the original async context.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicDeferredAbrupt
open ModuleDynamic
open DynamicSource (Script Operand Conversion converts converted calls)

def decode (strict : Bool) (source : String) : Option Script := do
  DynamicSource.parseWith "defer" (← Runtime.tokenize strict source)

def Reads (strict : Bool) (source : String) (s : Script) : Prop :=
  Negative.Imports.Permitted strict (DynamicDormant.phaseSite "defer") ∧
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧
      DynamicSource.parseWith "defer" ts = some s

theorem decoded {strict source s} (h : decode strict source = some s) : Reads strict source s := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨⟨rfl,.defer,.one .ordinary,.value⟩,ts,Runtime.tokenize_sound scan,read⟩

def check (strict : Bool) : List Modules.File → Bool
  | [root] =>
    match decode strict root.source with
    | none => false
    | some s =>
      match s.program.argument with
      | .string _ => false
      | .object v =>
        let p := s.program
        let c := Cause.conversion v
        converts s.operand p.argument && p.frame.entersOnce &&
          p.test.observes c && accepts p c true false && accepts p c true true
  | _ => false

structure Rejected (strict : Bool) (root : Modules.File) (s : Script) (v : Values.Text) : Prop where
  read : Reads strict root.source s
  entered : s.program.frame.entersOnce = true
  specifier : s.program.argument = .object v
  conversion : Conversion s.operand s.program.argument (calls s.operand)
  failed : DynamicSource.Rejects root.name s.program.argument [] [] (.conversion v)
  assertion : s.program.test.observes (.conversion v) = true
  delivered : ∀ early, ∃ last, Success s.program (.conversion v) early last

def Pass (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root s v, files = [root] ∧ Rejected strict root s v

theorem sound {strict files} (ok : check strict files = true) : Pass strict files := by
  unfold check at ok
  split at ok
  next root =>
    split at ok
    next => contradiction
    next s read =>
      split at ok
      next => contradiction
      next v argument =>
        simp only [Bool.and_eq_true_iff] at ok
        obtain ⟨⟨⟨⟨arg,entered⟩,assertion⟩,late⟩,early⟩ := ok
        refine ⟨root,s,v,rfl,decoded read,entered,argument,converted arg,?_,assertion,?_⟩
        · rw [argument]; exact .abrupt
        intro now
        cases now
        · exact accepted late
        · exact accepted early
  next => contradiction

theorem both {files} (ok : check false files = true) : ∀ strict, Pass strict files := by
  intro strict
  apply sound
  cases strict with
  | false => exact ok
  | true =>
    unfold check at *
    split at ok
    next => simpa only [decode,Runtime.tokenize_strict] using ok
    next => contradiction

theorem Rejected.no_load {strict root s v} (h : Rejected strict root s v) :
    (∃ x, s.operand = .raises x v ∧ calls s.operand = [x]) ∧
    DynamicSource.requests s.program.argument = [] := by
  have witness := h.conversion
  rw [h.specifier] at witness
  cases op : s.operand <;> rw [op] at witness <;> cases witness
  exact ⟨⟨_,rfl,rfl⟩,by rw [h.specifier]; rfl⟩

theorem Rejected.finished {strict root s v} (h : Rejected strict root s v) (early : Bool) :
    ∃ last, Success s.program (.conversion v) early last ∧ last.engine.queue = [] ∧
      last.assertions = [((Cause.conversion v).reason,true)] ∧ last.reports = [ModuleDynamic.returned] ∧
      last.engine.unhandled = [] := by
  obtain ⟨last,done⟩ := h.delivered early
  exact ⟨last,done,done.no_more_jobs,done.observation.assertion,done.observation.reports,
    done.observation.handled⟩

end JsProof.Test262.DynamicDeferredAbrupt
