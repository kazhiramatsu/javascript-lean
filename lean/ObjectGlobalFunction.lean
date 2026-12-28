import ObjectGlobalVarWrite
import ObjectDefineOwn

/-! ECMA-262 (2025) §§9.1.1.4.17 and 16.1.7 for an ordinary global,
a fresh function declaration and no conflicting lexical names. A
same-name var contributes no additional binding. Keep both the
descriptor definition and the subsequent Set in the trace. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.GlobalVar
open TopLevel
variable {S : Type} {h t : Heap S}

def bindFunction (idx : ObjectId) (h : Heap S) (k : Key) (fn : ObjectId) :
    Option (Heap S) := do
  let o ← h.node idx
  if o.own k = none ∧ o.extensible = true then
    let next ← Properties.define o k (.full (varProperty (.object fn)))
    write idx (h.setNode idx next) k (.object fn) (.object fn)
  else none

def FunctionBound (idx : ObjectId) (getter : Calls S) (h : Heap S) (k : Key)
    (fn : ObjectId) (t : Heap S) :=
  ∃ o next, h.node idx = some o ∧ o.own k = none ∧ o.extensible = true ∧
    Properties.Applied o k (.full (varProperty (.object fn))) next ∧
    ∀ strict, Assigned idx getter strict (h.setNode idx next) k (.object fn) (.object fn) t

theorem functionBound (getter : Calls S) (ok : bindFunction idx h k fn = some t) :
    FunctionBound idx getter h k fn t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next fresh =>
    obtain ⟨next,step,done⟩ := Assign.bind_some_iff.mp rest
    exact ⟨o,next,node,fresh.1,fresh.2,Properties.define_iff.mp step,assigned getter done⟩
  next => cases rest

theorem FunctionBound.kept (ok : FunctionBound idx getter h k fn t) :
    Get getter t idx k (.object idx) 1 (.normal (.object fn),t) := by
  obtain ⟨_,_,_,_,_,_,both⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,read⟩ := both false
  exact read

end JsProof.Objects.GlobalVar
