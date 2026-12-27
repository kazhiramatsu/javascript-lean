import Test262StringEvalVarCall

/-! Every assertion first resolves String, evaluates its one argument
with the resulting heap, converts the result and checks strict equality.
Successful runs retain the post-eval global state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringEvalVar
open Objects
open Objects.Strings
open Values (Text)
open StringScripts (World getter)
open StringCreation (realm)

structure Program where
  first : Text
  second : Text
  source : Text
  last : Text
  deriving Lean.ToExpr

def spelling := Assignments.ascii "undefined"

def step (allow : Permission) (strict : Bool) (h : World) (a : Argument) (expected : Text) :
    Option World := do
  let (.normal v,t) ← StringHint.applyString realm h false (evaluate allow strict a) | none
  guard (v = .primitive (.text spelling))
  guard (StringCreation.strictText expected v)
  return t

def Observed (strict : Bool) (h : World) (a : Argument) (expected : Text) (t : World) :=
  ∃ u w converted, Get getter h 36 (PrimitiveHome.key "String") (.object 36) 3
    (.normal (.object 35),u) ∧ Input strict u a w ∧
    Coerced realm.ops w .undef .string realm.ops.codec.asText converted ∧
    Creation.Finished realm false converted (.normal (.primitive (.text spelling)),t) ∧
    StringCreation.strictText expected (.primitive (.text spelling)) = true

theorem observed {allow : Permission} (ok : step allow strict h a expected = some t) :
    Observed strict h a expected t := by
  obtain ⟨⟨c,out⟩,run,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | throwValue | typeError => cases rest
  | normal v =>
    obtain ⟨_,value,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,same,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    cases ScopeEval.allowed value
    obtain ⟨u,x,w,converted,get,operand,_,coerced,done⟩ := StringHint.applied run
    obtain ⟨eq,argument⟩ := input operand
    cases eq
    exact ⟨u,w,converted,get,argument,coerced,done,ScopeEval.allowed same⟩

def execute (allow : Permission) (strict : Bool) (p : Program) := do
  let a ← step allow strict start .binding p.first
  let b ← step allow strict a .discard p.second
  step allow strict b (.script p.source) p.last

def Runs (strict : Bool) (p : Program) (w : World) :=
  ∃ a b, Observed strict start .binding p.first a ∧
    Observed strict a .discard p.second b ∧
    Observed strict b (.script p.source) p.last w

theorem ran {allow : Permission} (ok : execute allow strict p = some w) :
    Runs strict p w := by
  unfold execute at ok
  obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,second,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨a,b,observed first,observed second,observed last⟩

def enabled : Permission := fun _ => true

theorem granted {allow : Permission} (p : Program) (yes : allow p.source = true) (strict : Bool) :
    execute allow strict p = execute enabled strict p := by
  let run := fun test : Bool => do
    let a ← step enabled strict start .binding p.first
    let b ← step enabled strict a .discard p.second
    step (fun _ => test) strict b (.script p.source) p.last
  exact congrArg run yes

def check (p : Program) :=
  (execute enabled false p).isSome && (execute enabled true p).isSome

def Verified (p : Program) := ∀ strict, ∃ w, Runs strict p w ∧
  ∀ allow : Permission, allow p.source = true → execute allow strict p = some w

theorem verified (ok : check p = true) : Verified p := by
  intro strict
  have someRun : (execute enabled strict p).isSome = true := by
    cases strict
    · exact ((Bool.and_eq_true ..).mp ok).1
    · exact ((Bool.and_eq_true ..).mp ok).2
  cases hit : execute enabled strict p with
  | none => rw [hit] at someRun;cases someRun
  | some w =>
    exact ⟨w,ran hit,fun _ yes => (granted p yes strict).trans hit⟩

end JsProof.Test262.StringEvalVar
