import Test262StringEvalVarEnv

/-! Direct eval reads the intrinsic before the compilation gate.
The result of a var statement without an initializer is empty.
PerformEval maps that completion to the undefined value. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEvalVar
open Objects
open StringScripts (World getter)
open Values (Text)
open PrimitiveHome (key)

abbrev Permission := Text → Bool

def completed (result : Option Objects.Value) := result.getD .undef

def directWhen (allowed : Bool) (strict : Bool) (source : Text) : StringHint.Evaluate :=
  fun h => do
    let (v,t) ← StringMutation.read h 36 (key "eval")
    guard (v = .object 37)
    guard allowed
    let n ← inner source
    let u ← introduce strict t n
    return (completed none,u)

def direct (allow : Permission) (strict : Bool) (source : Text) :=
  directWhen (allow source) strict source

def Evaluated (strict : Bool) (source : Text) (h u : World) :=
  ∃ t n, Get getter h 36 (key "eval") (.object 36) 3 (.normal (.object 37),t) ∧
    Parsed source n ∧ Introduced strict t n u

theorem evaluated {allow : Permission} (ok : direct allow strict source h = some (v,u)) :
    allow source = true ∧ v = .undef ∧ Evaluated strict source h u := by
  obtain ⟨⟨fn,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,guarded,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,permit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨n,text,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,transition,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  cases ScopeEval.allowed guarded
  exact ⟨ScopeEval.allowed permit,rfl,t,n,StringMutation.read_iff.mp read,parsed text,
    introduced transition⟩

theorem denied {allow : Permission} (blocked : allow source = false) (strict : Bool) (h : World) :
    direct allow strict source h = none := by
  cases hit : direct allow strict source h with
  | none => rfl
  | some pair =>
    obtain ⟨_,_⟩ := pair
    exact Bool.false_ne_true (blocked.symm.trans (evaluated hit).1) |>.elim

theorem permitted {allow : Permission} (yes : allow source = true) (strict : Bool) (h : World) :
    direct allow strict source h = direct (fun _ => true) strict source h := by
  exact congrArg (fun b => directWhen b strict source h) yes

inductive Argument where
  | binding
  | discard
  | script (source : Text)
  deriving Lean.ToExpr

def evaluate (allow : Permission) (strict : Bool) : Argument → StringHint.Evaluate
  | .binding => fun h => do
    let (v,t) ← StringMutation.read h 36 (key "undefined")
    guard (v = .undef)
    return (v,t)
  | .discard => fun h => some (.undef,h)
  | .script source => direct allow strict source

inductive Input (strict : Bool) (h : World) : Argument → World → Prop where
  | binding : Get getter h 36 (key "undefined") (.object 36) 3 (.normal .undef,t) →
      Input strict h .binding t
  | discard : Input strict h .discard h
  | script : Evaluated strict source h t → Input strict h (.script source) t

theorem input {allow : Permission} (ok : evaluate allow strict a h = some (v,t)) :
    v = .undef ∧ Input strict h a t := by
  cases a with
  | binding =>
    obtain ⟨⟨x,w⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,guarded,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    cases ScopeEval.allowed guarded
    exact ⟨rfl,.binding (StringMutation.read_iff.mp read)⟩
  | discard => cases ok; exact ⟨rfl,.discard⟩
  | script => exact ⟨(evaluated ok).2.1,.script (evaluated ok).2.2⟩

end JsProof.Test262.StringEvalVar
