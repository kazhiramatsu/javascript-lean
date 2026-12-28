import ObjectGlobalFunction

/-! ECMA-262 (2025) §§9.1.1.4.17 and 19.2.1.3. A fresh function
in a non-strict direct eval at global scope creates a configurable
binding. The extra Set after DefineProperty is part of the algorithm. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.EvalFreshFunction
variable {S : Type} {h t : Heap S}

def publish (idx : ObjectId) (calls : Calls S) (h : Heap S) (k : Key) (fn : ObjectId) :
    Option (Heap S) := do
  let o ← h.node idx
  if o.own k = none ∧ o.extensible = true then
    let next ← Properties.define o k (.full (.fresh (.object fn)))
    let (.normal true,u) ← Objects.set calls (h.setNode idx next) idx k (.object fn)
      (.object idx) 1 | none
    if (u.node idx).bind (·.own k) = some (.fresh (.object fn)) then return u else none
  else none

def Published (idx : ObjectId) (calls : Calls S) (h : Heap S) (k : Key) (fn : ObjectId)
    (t : Heap S) :=
  ∃ o next, h.node idx = some o ∧ o.own k = none ∧ o.extensible = true ∧
    Properties.Applied o k (.full (.data (.object fn) true true true)) next ∧
    Objects.Set calls (h.setNode idx next) idx k (.object fn) (.object idx) 1 (.normal true,t) ∧
    (t.node idx).bind (·.own k) = some (.data (.object fn) true true true)

theorem published {calls : Calls S} (ok : publish idx calls h k fn = some t) :
    Published idx calls h k fn t := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next fresh =>
    obtain ⟨next,defined,later⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,wrote,done⟩ := Assign.bind_some_iff.mp later
    split at done
    next =>
      split at done
      next kept =>
        cases done
        exact ⟨o,next,node,fresh.1,fresh.2,Properties.define_iff.mp defined,set_iff.mpr wrote,kept⟩
      next => cases done
    next => cases done
  next => cases rest

end JsProof.Objects.EvalFreshFunction
