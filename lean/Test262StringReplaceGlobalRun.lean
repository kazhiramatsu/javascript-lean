import Test262StringReplaceGlobalOrder

set_option backward.match.sparseCases false
namespace JsProof.Test262.StringReplaceGlobal
open Objects
open Values (Text Datum)
open StringScripts (World)

structure Program where
  input : Input
  replacement : Datum
  expected : Text
  deriving Lean.ToExpr

def execute (p : Program) : Option World := do
  let (s,r,h) ← prepare p.input
  let (v,t) ← StringPatternTemplate.evaluate h (.value p.replacement)
  let (out,u) ← StringPatternReplace.invoke (StringPattern.matchesOps r) r t s v
  guard (decide (out = p.expected))
  return u

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ s r h v t u, Prepared p.input s r h ∧
    StringPatternTemplate.Evaluated h (.value p.replacement) v t ∧
    StringPatternReplace.Invoked (StringPattern.matchesOps r) r t s v p.expected u

theorem verified (ok : check p = true) : Verified p := by
  cases ran : execute p with
  | none => rw [check,ran] at ok;cases ok
  | some =>
    obtain ⟨⟨_,_,_⟩,ready,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨⟨_,_⟩,arg,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨out,_⟩,call,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,eq,_⟩ := Assign.bind_some_iff.mp rest
    have same : out = p.expected := of_decide_eq_true (GeneratorMeta.guarded eq)
    subst out
    exact ⟨_,_,_,_,_,_,prepared ready,StringPatternTemplate.evaluated arg,
      StringPatternReplace.invoked call⟩

end JsProof.Test262.StringReplaceGlobal
