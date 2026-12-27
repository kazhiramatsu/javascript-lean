import Test262EvalErrorsRules

/-! An early error allocates a fresh exception with the supplied intrinsic
SyntaxError prototype. It leaves existing nodes in place and prevents any
statement following the eval call from running. Ordinary evaluation and
unrecognized inputs yield no certificate here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.EvalErrors
open Values Negative DescriptorScripts

open Objects

def syntaxException (h : Store) (prototype : ObjectId) : Outcome State V :=
  let (i,t) := h.allocate { prototype := some prototype }
  (.throwValue (.object i),t)

def callback (p : Program) (strict : Bool) (h : Store) (prototype : ObjectId)
    (after : V → Store → Option (Outcome State V)) : Option (Outcome State V) := do
  let _ ← Inner.reason p strict
  Outcome.bind (syntaxException h prototype) after

def Caught (p : Program) (strict : Bool) : Prop :=
  ∀ (h : Store) (proto : ObjectId) (after : V → Store → Option (Outcome State V)),
    ∃ t o, callback p strict h proto after = some (.throwValue (.object h.nodes.length),t) ∧
      t.node h.nodes.length = some o ∧ o.prototype = some proto ∧
      ∀ i old, h.node i = some old → t.node i = some old

theorem caught {p : Program} {strict : Bool} {why : Rule}
    (failure : Inner.reason p strict = some why) : Caught p strict := by
  intro h proto after
  let error : Object := { prototype := some proto }
  refine ⟨(h.allocate error).2,error,?_,Heap.node_allocate h error,rfl,?_⟩
  · rw [callback,failure]; rfl
  · intro i old hit
    exact Heap.allocate_preserves hit error

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ Completes strict helper p ∧ Caught p strict

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Option Program}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parseProgram ts = p)
    (evaluated : p.any (check m helper) = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  cases p with
  | none => cases evaluated
  | some actual =>
    obtain ⟨none,_,why⟩ := checked_reason (p := actual) (m := m) (helper := helper) evaluated strict required
    exact ⟨ts,actual,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
      ⟨none,_,explained why⟩,caught why⟩

end JsProof.Test262.EvalErrors
