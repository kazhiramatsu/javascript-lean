import Test262StringGetterSetup

/-! Observe a single call on the freshly declared receiver. A result
binding is established before checking any counters. In a throws
assertion the counter reads instead use the heap at abrupt completion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringGetter
open Objects
open Values (Datum)
open StringScripts (State World Expected)

inductive Action where
  | assign (name : String)
  | typeError
  | harness
  deriving Repr, Lean.ToExpr

structure Program where
  subject : Subject
  name : String
  action : Action
  assertions : List (String × Datum)
  deriving Repr, Lean.ToExpr

abbrev Trace := Strings.Trace State

def save (out : Trace) : Action → Option World
  | .assign name => do
    let .normal d := out.result | none
    if (out.heap.extra.binding name).isNone then
      return {out.heap with extra.locals :=
        ⟨name,.primitive d,false⟩ :: out.heap.extra.locals}
    else none
  | .typeError =>
    if Expected.test out .typeError then some out.heap else none
  | .harness =>
    if Expected.test out .harness then some out.heap else none

def Saved (out : Trace) (t : World) : Action → Prop
  | .assign name => ∃ d, out.result = .normal d ∧ (out.heap.extra.binding name).isNone = true ∧
      t = {out.heap with extra.locals := ⟨name,.primitive d,false⟩ :: out.heap.extra.locals} ∧
      t.extra.read name = some (.primitive d)
  | .typeError => StringScripts.Observed out .typeError ∧ t = out.heap
  | .harness => StringScripts.Observed out .harness ∧ t = out.heap

def reads (p : Program) : StringScripts.Program :=
  p.assertions.map (fun pair => .read pair.1 pair.2)

def evaluate (p : Program) : Option World := do
  let r ← declare p.subject
  let .object i ← r.heap.extra.read p.subject.name | none
  let m ← StringForm.library.method p.name
  let out ← (m.plan (.object i) []).run (operations r.table) r.heap
  let t ← save out p.action
  StringScripts.run StringForm.library t (reads p)

def ConversionPath (table : Table) (h : World) (i : ObjectId) (m : Strings.Form)
    (out : Trace) :=
  ∀ d, out.result = .normal d →
    ∃ s v, Conversion.IsPrimitive v ∧ Ordered table h i .string v out.heap ∧
      StringScripts.codec.asText v = some (.normal s) ∧
      m.Answer s d ∧ out.events = [.text (.object i) (.normal s)]

def Evaluation (p : Program) (t : World) : Prop :=
  ∃ (r : Realm) (i : ObjectId) (m : Strings.Form) (out : Trace) (post : World),
    Declared p.subject r ∧ r.heap.extra.read p.subject.name = some (.object i) ∧
    StringForm.library.method p.name = some m ∧
    Strings.Executes (operations r.table) r.heap (m.plan (.object i) []) out ∧
    Strings.Effects (operations r.table) r.heap out.events out.result out.heap ∧
    ConversionPath r.table r.heap i m out ∧ Saved out post p.action ∧
    StringScripts.Runs StringForm.library post (reads p) t

theorem saved (ok : save out action = some t) : Saved out t action := by
  cases action with
  | assign name =>
    rw [save] at ok
    split at ok
    next d yes =>
      split at ok
      next fresh => cases ok;exact ⟨d,yes,fresh,rfl,read_local _ _ _⟩
      next => cases ok
    next => cases ok
  | typeError | harness =>
    rw [save] at ok
    split at ok
    next hit => cases ok;exact ⟨StringScripts.observed hit,rfl⟩
    next => cases ok

theorem evaluated (ok : evaluate p = some t) : Evaluation p t := by
  obtain ⟨r,decl,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | object i =>
    obtain ⟨m,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨c,u,events⟩,run,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨post,stored,reads⟩ := Assign.bind_some_iff.mp rest
    have exec := Strings.run_iff.mp run
    refine ⟨r,i,m,_,post,declared decl,read,found,exec,Strings.effects exec,?_,
      saved stored,StringScripts.runs reads⟩
    intro d eq
    change c = .normal d at eq
    cases eq
    exact returned run
  | _ => cases rest

def check (p : Program) := (evaluate p).isSome
def Verified (p : Program) := StringForm.library.Specified ∧ ∃ t, Evaluation p t

theorem verified (ok : check p = true) : Verified p := by
  rw [check] at ok
  cases hit : evaluate p with
  | some t => exact ⟨StringForm.specified,t,evaluated hit⟩
  | none => rw [hit] at ok;cases ok

end JsProof.Test262.StringGetter
