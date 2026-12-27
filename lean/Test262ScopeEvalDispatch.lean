import Test262ScopeEvalConflict

/-!
The projected ordinary object has an own method, getter or setter. A
proved failing callback propagates the allocated error through ordinary
[[Get]] and [[Set]]. Suspended generators enter the body only on next.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

def raised (proto : ObjectId) : Calls DescriptorScripts.State :=
  fun _ _ _ h => EvalErrors.syntaxException h proto

def receiver (name : String) (d : Descriptor) : Object :=
  ({} : Object).put (ParameterScope.key name) d

def heap (name : String) (d : Descriptor) : ObjectStore :=
  ⟨[receiver name d,{},{}],{}⟩

theorem own (name : String) (d : Descriptor) :
    Search (heap name d) 0 (ParameterScope.key name) 1 (some ⟨0,d⟩) :=
  .own (o := receiver name d) rfl (Object.own_put ..)

def MethodRead (name : String) : Prop :=
  let h := heap name (.data (.object 1) true true true)
  Get (raised 2) h 0 (ParameterScope.key name) (.object 0) 1 (.normal (.object 1),h)

theorem method_read (name : String) : MethodRead name :=
  ⟨_,own name (.data (.object 1) true true true),.data⟩

def GetterRaised (p : Conflict) (strict : Bool) (name : String) : Prop :=
  let h := heap name (.accessor (some 1) none true true)
  ∀ after, ∃ t,
    callback p strict h 2 after = some (.throwValue (.object h.nodes.length),t) ∧
    Get (raised 2) h 0 (ParameterScope.key name) (.object 0) 1
      (.throwValue (.object h.nodes.length),t)

def SetterRaised (p : Conflict) (strict : Bool) (name : String) : Prop :=
  let h := heap name (.accessor none (some 1) true true)
  ∀ after, ∃ t,
    callback p strict h 2 after = some (.throwValue (.object h.nodes.length),t) ∧
    Set (raised 2) h 0 (ParameterScope.key name) (.primitive .null) (.object 0) 1
      (.throwValue (.object h.nodes.length),t)

theorem getter_raised {p : Conflict} {strict d} (failure : p.failure strict = some d)
    (name : String) : GetterRaised p strict name := by
  dsimp only [GetterRaised]
  let h := heap name (.accessor (some 1) none true true)
  intro after
  refine ⟨(EvalErrors.syntaxException h 2).2,?_,_,own name (.accessor (some 1) none true true),?_⟩
  · rw [callback,failure]; rfl
  · exact .getter

theorem setter_raised {p : Conflict} {strict d} (failure : p.failure strict = some d)
    (name : String) : SetterRaised p strict name := by
  dsimp only [SetterRaised]
  let h := heap name (.accessor none (some 1) true true)
  intro after
  refine ⟨(EvalErrors.syntaxException h 2).2,?_,_,own name (.accessor none (some 1) true true),?_⟩
  · rw [callback,failure]; rfl
  · exact .setter

def Site.status (s : Site) : ParameterScope.Status :=
  if s.deferred then .suspended else .entered

def arrival (p : Conflict) (strict resume : Bool) (h : ObjectStore) (proto : ObjectId)
    (after : Callback) : Option (Effect Objects.Value) := do
  let _ ← ParameterScope.deliver p.site.status resume {}
  callback p strict h proto after

def Triggered (p : Conflict) (strict : Bool) : Prop :=
  (∀ h proto after,
    arrival p strict p.site.deferred h proto after = callback p strict h proto after ∧
    arrival p strict (!p.site.deferred) h proto after = none) ∧
  match p.site with
  | .method _ name | .genMethod _ name _ => MethodRead name
  | .getter _ name => GetterRaised p strict name
  | .setter _ name _ => SetterRaised p strict name
  | _ => True

theorem triggered {p : Conflict} {strict d} (failure : p.failure strict = some d) :
    Triggered p strict := by
  constructor
  · intro h proto after
    unfold arrival Site.status
    cases p.site.deferred <;> exact ⟨rfl,rfl⟩
  · cases p.site with
    | method | genMethod => exact method_read _
    | getter => exact getter_raised failure _
    | setter => exact setter_raised failure _
    | immediate | declaration | arrow | generator => trivial
end JsProof.Test262.ScopeEval
