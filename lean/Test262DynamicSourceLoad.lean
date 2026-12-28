import Test262DynamicSourceRead

/-!
A source-phase request has a distinct continuation. A successfully
parsed JavaScript Module Record has an empty [[ModuleSource]] slot.
This particular SyntaxError precedes any linking or evaluation.

Model the effect of linking and evaluation on an arbitrary state.
A host that supplies a source object instead follows the fulfillment
branch. Neither an unrecognized module nor an absent file can stand in
for a JavaScript Module Record here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicSource
open ModuleDynamic

inductive Phase where
  | evaluation | source
  deriving Repr, DecidableEq

inductive Response where
  | reject (cause : Cause)
  | fulfill (value : Async.Value)
  deriving Repr

structure Loaded where
  record : Modules.Record
  moduleSource : Option Async.Value

structure Host (σ : Type) where
  link : Modules.Record → σ → Option σ
  evaluate : Modules.Record → σ → Option (Response × σ)

def continueImport (api : Host σ) (m : Loaded) (state : σ) :
    Phase → Option (Response × σ)
  | .evaluation => do api.evaluate m.record (← api.link m.record state)
  | .source =>
    match m.moduleSource with
    | none => some (.reject .noSource,state)
    | some v => some (.fulfill v,state)

theorem missing_source (api : Host σ) (record : Modules.Record) (state : σ) :
    continueImport api ⟨record,none⟩ state .source = some (.reject .noSource,state) := rfl

theorem supplied_source (api : Host σ) (record : Modules.Record) (state : σ) (v : Async.Value) :
    continueImport api ⟨record,some v⟩ state .source = some (.fulfill v,state) := rfl

inductive Conversion : Operand → Argument → List String → Prop where
  | literal : Conversion .literal (.string path) []
  | returns : Conversion (.returns x path) (.string path) [x]
  | raises : Conversion (.raises x v) (.object v) [x]

def calls : Operand → List String
  | .literal => []
  | .returns key _ | .raises key _ => [key]

def converts : Operand → Argument → Bool
  | .literal,.string _ => true
  | .returns _ s,.string p => decide (s = p)
  | .raises _ v,.object w => decide (v = w)
  | _,_ => false

theorem converted {input arg} (h : converts input arg = true) : Conversion input arg (calls input) := by
  cases input <;> cases arg <;> simp only [converts] at h
  · exact .literal
  · contradiction
  · cases of_decide_eq_true h; exact .returns
  · contradiction
  · contradiction
  · cases of_decide_eq_true h; exact .raises

def emptyModule (caller path : String) (f : Modules.File) : Bool :=
  decide (caller ≠ path) && decide (f.name = path) &&
    decide (Modules.fileFormat path = some .javascript) &&
    match Modules.tokenizeModule f.source with
    | some [] => true
    | _ => false

structure JavaScript (caller path : String) (f : Modules.File) : Prop where
  other : caller ≠ path
  name : f.name = path
  format : Modules.fileFormat path = some .javascript
  scanned : Runtime.Lex.Scanned false true (bytes f.source) []
  parsed : Modules.javascript f.source = some (.valid {})

theorem loaded {caller path f} (h : emptyModule caller path f = true) : JavaScript caller path f := by
  unfold emptyModule at h
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨other,name⟩,format⟩,scan⟩ := h
  split at scan
  next ok =>
    refine ⟨of_decide_eq_true other,of_decide_eq_true name,of_decide_eq_true format,
      Modules.tokenized ok,?_⟩
    rw [Modules.javascript,ok]
    rfl
  next => contradiction

def requests : Argument → List (Phase × String)
  | .object _ => []
  | .string name => [(.source,name)]

inductive Rejects (caller : String) :
    Argument → List Modules.File → List (Phase × String) → Cause → Prop where
  | abrupt : Rejects caller (.object v) [] [] (.conversion v)
  | source : JavaScript caller path f →
      (∀ (σ : Type) (api : Host σ) (s : σ),
        continueImport api ⟨{},none⟩ s .source = some (.reject .noSource,s)) →
      Rejects caller (.string path) [f] [(.source,path)] .noSource

def failure (caller : String) : Argument → List Modules.File → Option Cause
  | .object msg,[] => some (.conversion msg)
  | .string path,[f] => if emptyModule caller path f then some .noSource else none
  | _,_ => none

theorem rejected {caller arg deps c} (ok : failure caller arg deps = some c) :
    Rejects caller arg deps (requests arg) c := by
  cases arg with
  | object v =>
    cases deps with
    | nil => cases ok; exact .abrupt
    | cons => contradiction
  | string path =>
    cases deps with
    | nil => contradiction
    | cons f fs =>
      cases fs with
      | cons => contradiction
      | nil =>
        rw [failure] at ok
        split at ok
        next checked =>
          cases ok
          exact .source (loaded checked) (fun _ api s => missing_source api {} s)
        next => contradiction

theorem abrupt_no_request {caller v deps rs c}
    (ok : Rejects caller (.object v) deps rs c) :
    deps = [] ∧ rs = [] ∧ c.reason = .scalar (.text v) := by
  cases ok
  exact ⟨rfl,rfl,rfl⟩

theorem javascript_request {caller path deps rs c}
    (ok : Rejects caller (.string path) deps rs c) :
    (∃ f, deps = [f] ∧ JavaScript caller path f) ∧
      rs = [(.source,path)] ∧ c = .noSource ∧ c.name = some "SyntaxError" := by
  cases ok with
  | source evidence _ => exact ⟨⟨_,rfl,evidence⟩,rfl,rfl,rfl⟩

end JsProof.Test262.DynamicSource
