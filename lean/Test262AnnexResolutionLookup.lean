import Test262AnnexOverwrite

/-!
A fresh var err and global direct eval with a branch-local function. The post-eval IdentifierReference is evaluated under a real try/catch. A missing f would write a non-undefined ReferenceError to err. A successful resolution bypasses the catch and preserves every property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexResolution
open AnnexEval (V State Form)
open GeneratorMeta (key str repack unpack)

/-- Model only data globals with no inherited f. An unresolvable
reference allocates a fresh opaque ReferenceError. Accessors are
outside the fragment, not caught exceptions. -/
def reference (s : State) : V × State :=
  let (id,w) := s.functions.fresh .plain {}
  (.object id,{s with functions := w})

def readF : TryFlow.Action State V := fun s =>
  match s.globals.own (key "f") with
  | some (.data v ..) => some (.normal (some v),s)
  | some (.accessor ..) => none
  | none =>
    let (ex,t) := reference s
    some (.thrown ex,t)

def remember : TryFlow.Handler State V := fun ex s => do
  let g ← AnnexEval.overwrite s.globals "err" ex
  pure (.normal (some ex),{s with globals := g})

theorem bypassed {s : State} {v w e c}
    (present : s.globals.own (key "f") = some (.data v w e c)) :
    TryFlow.Execution .undef readF (some remember) none s (.normal (some v),s) := by
  exact TryFlow.bypass (e := .normal (some v)) (by rw [readF,present]) rfl

theorem caught {s : State} {old e c} (gone : s.globals.own (key "f") = none)
    (ready : s.globals.own (key "err") = some (.data old true e c)) :
    let (ex,t) := reference s
    let u := {t with globals := t.globals.put (key "err") (.data ex true e c)}
    TryFlow.Execution .undef readF (some remember) none s (.normal (some ex),u) ∧
    AnnexEval.own u.globals "err" = some ex ∧ ex ≠ .undef := by
  have hit : readF s = some (.thrown (reference s).1,(reference s).2) := by
    rw [readF,gone]
  refine ⟨TryFlow.caught (e := .normal (some (reference s).1)) hit ?_,repack (Objects.Object.own_put ..) rfl,by intro h; cases h⟩
  exact repack (AnnexEval.overwrite_iff.mpr ⟨_,_,_,ready,rfl⟩) rfl

def errDesc := Objects.Descriptor.data .undef true true false

def instantiate (form : Form) : Option State := do
  let g ← LexicalDynamic.declare AnnexOverwrite.realm.globals (key "err") false
  let s ← AnnexEval.bindings .absent .global true form.declarations {AnnexOverwrite.realm with globals := g}
  AnnexEval.executeBlock .global ⟨form,.undef⟩ s

def initial := {AnnexOverwrite.realm with globals := AnnexOverwrite.realm.globals.put (key "err") errDesc}

def prepared (form : Form) :=
  let basic := {initial with globals := initial.globals.put (key "f") (.fresh .undef)}
  match form with
  | .bothLeft => {basic with globals := basic.globals.put (key "_f") (.fresh .undef)}
  | .bothRight => {initial with globals :=
      (initial.globals.put (key "_f") (.fresh .undef)).put (key "f") (.fresh .undef)}
  | _ => basic

def installed (form : Form) := AnnexBinding.published .global (prepared form) .undef

def fresh : V := .object (AnnexOverwrite.globalId + 2)

theorem installed_script (form) :
    instantiate form = some (installed form) ∧
    (installed form).globals.own (key "f") = some (.fresh fresh) ∧
    (installed form).globals.own (key "err") = some errDesc ∧
    AnnexEval.invoke (installed form) fresh = some .undef := by
  cases form <;> exact ⟨rfl,rfl,rfl,rfl⟩

def attempt (form : Form) : Option V := do
  let s ← instantiate form
  let (.normal _,out) ← TryFlow.run .undef readF (some remember) none s | none
  AnnexEval.own out.globals "err"

theorem resolved (form) :
    TryFlow.Execution .undef readF (some remember) none
      (installed form) (.normal (some fresh),installed form) ∧
    attempt form = some .undef := by
  obtain ⟨program,f,err,_⟩ := installed_script form
  have run := bypassed f
  exact ⟨run,repack program (repack (TryFlow.run_iff.mpr run) (repack err rfl))⟩

end JsProof.Test262.AnnexResolution
