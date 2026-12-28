import Test262AnnexCatchLoop

/-!
An assertion inside a successful Script always compares concrete primitive values. Check the unobserved outer err as well as the three source assertions. A closure created before a catch and a read after exit both see the prior outer value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCatch
open TryCatch (V World fetch catchAs)
open GeneratorMeta (unpack repack)
open Values (Text Datum)

structure LoopCase where
  seed : Text
  kind : Kind
  prior : Datum
  middle : Datum
  last : Datum
  deriving Lean.ToExpr

inductive Program where
  | loop (p : LoopCase)
  | simple (p : Redeclared)
  deriving Lean.ToExpr

def values (strict : Bool) (s : World) : Option (List V) := do
  let a ← fetch strict "before" s
  let b ← fetch strict "during" s
  let c ← fetch strict "after" s
  let d ← fetch strict "err" s
  pure [a,b,c,d]

def expect (p : LoopCase) : List V :=
  [.primitive p.prior,.primitive p.middle,.primitive p.last,.undef]

def reading (strict : Bool) (p : LoopCase) : Option (List V) := do
  let s ← enterLoop strict p.kind (stringValue p.seed)
  values strict s

def test (strict : Bool) : Program → Bool
  | .loop p => decide (reading strict p = some (expect p))
  | .simple p => decide (simple strict p = some (stringValue p.expected))

def Post (strict : Bool) : Program → Prop
  | .loop p => ∃ t,
      TryCatch.Accepted (TryFlow.raise (stringValue p.seed))
        (catchAs "err" (body strict p.kind)) initial t ∧
      t.extra.inside = [] ∧ values strict t = some (expect p)
  | .simple p =>
      simple strict p = some (stringValue p.expected) ∧ p.expected = p.before

theorem test_iff {strict p} : test strict p = true ↔ Post strict p := by
  cases p with
  | simple p =>
    rw [test,Post,decide_eq_true_eq]
    constructor
    · intro ok
      exact ⟨ok,Values.Datum.text.inj (Objects.Value.primitive.inj
        (Option.some.inj (ok.symm.trans (outer_retained ..))))⟩
    · exact And.left
  | loop p =>
    rw [test,Post,decide_eq_true_eq]
    constructor
    · intro ok
      obtain ⟨s,flow,result⟩ := unpack ok
      obtain ⟨_,_,_,_,_,_,_,_,exit⟩ := entered.mp flow
      exact ⟨s,TryCatch.accept_iff.mp flow,by rw [exit];rfl,result⟩
    · rintro ⟨_,flow,_,read⟩
      exact repack (TryCatch.accept_iff.mpr flow) read

def check (p : Program) := test false p && test true p
def Observed (p : Program) := ∀ strict, Post strict p

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,test_iff,test_iff]
  constructor
  · intro both strict
    cases strict
    · exact both.1
    · exact both.2
  · exact fun post => ⟨post _,post _⟩

end JsProof.Test262.AnnexCatch
