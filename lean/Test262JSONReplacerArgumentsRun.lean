import Test262JSONReplacerArgumentsTrace

/-! Allocate the log and callback before evaluating the declarations.
The second serialization uses the same live input and has no replacer.
Compare the two normal results before checking the logged arrays. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerArguments
open Objects
open JSONCallback (World initial localValue)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Program where
  bindings : Bindings
  target : String
  claims : List Claim
  deriving Repr, Lean.ToExpr

def start : ObjectId × ObjectId × World :=
  let (log,s) := initial.heap.allocate (Arrays.build (some 1) 0 [])
  (log, JSONInterceptor.install {initial with heap := s})

def reference (p : Program) : JSONCallback.Invocation :=
  {value := .term (.variableRef p.target)}

def run (p : Program) : Option World := do
  let (log,fn,w) := start
  let t ← declarations w p.bindings
  let v ← localValue t p.target
  let (.normal actual,u) ← JSONInterceptor.run fn (body log) t v | none
  let (.normal expected,z) ← JSONCallback.call u (reference p) | none
  guard (decide (actual = expected))
  return z

def Ran (p : Program) (z : World) : Prop :=
  ∃ log fn w t v result u,
    start = (log,fn,w) ∧ Declared w p.bindings t ∧
    localValue t p.target = some v ∧
    JSONInterceptor.Ran fn (body log) t v (.normal result,u) ∧
    JSONCallback.Called u (reference p) (.normal result,z)

theorem ran {p z} (ok : run p = some z) : Ran p z := by
  unfold run at ok
  obtain ⟨t,decls,ok⟩ := bind_some_iff.mp ok
  obtain ⟨v,found,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨first,u⟩,called,ok⟩ := bind_some_iff.mp ok
  cases first with
  | normal result =>
    obtain ⟨⟨second,h⟩,checked,ok⟩ := bind_some_iff.mp ok
    cases second with
    | normal expected =>
      obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
      rw [← of_decide_eq_true (acceptedGuard same)] at checked
      cases ok
      exact ⟨_,_,_,t,v,result,u,rfl,declared decls,found,
        JSONInterceptor.ran called,JSONCallback.called checked⟩
    | _ => cases ok
  | _ => cases ok

def check (p : Program) := match run p with
  | some t => compareAll start.1 t p.claims
  | none => false

def Verified (p : Program) := ∃ t, Ran p t ∧ Comparisons start.1 t p.claims

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases did : run p with
  | none => rw [did] at ok;cases ok
  | some t =>
    rw [did] at ok
    exact ⟨t,ran did,comparisons ok⟩

end JsProof.Test262.JSONReplacerArguments
