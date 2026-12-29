import Test262DynamicLookupCompile

/-! The projection contains no inherited entries at the keys of parsed
globals and ordinary records. Vars use Script declaration instantiation.
A bare name must resolve before [[Get]], while a missing property of
the global object returns undefined. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLookup
open Objects
open BoundInvocation (key)
open DescriptorScripts (V root prototypeKey)
open TopLevel (Env Goal varProperty)

abbrev State := List (ObjectId × Body)
abbrev World := Heap State

def globalId := DynamicFunction.base.nodes.length
def errorProto := globalId + 1
def refError := globalId + 2

def initial : World :=
  ⟨DynamicFunction.base.nodes ++ [{},{prototype := some root},
    FunctionGate.functionWith errorProto false],[]⟩

def inert : Calls State := fun _ _ _ h => (.typeError,h)

theorem globals :
    initial.node globalId = some {} ∧
    (∀ strict, (Goal.script strict).thisValue globalId = .object globalId) ∧
    Get inert initial refError prototypeKey (.object refError) 1
      (.normal (.object errorProto),initial) :=
  ⟨rfl,fun _ => rfl,get_iff.mpr rfl⟩

def peek (h : World) (i : ObjectId) (x : String) : Option (Option V) := do
  let o ← h.node i
  match o.own (key x) with
  | some (.data v _ _ _) => return some v
  | some _ => none
  | none => do
    guard o.prototype.isNone
    return none

variable {h t : World} {i : ObjectId} {x : String} {v : V}

theorem found (ok : peek h i x = some (some v)) :
    Get inert h i (key x) (.object i) 1 (.normal v,h) := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  cases desc : o.own (key x) with
  | none =>
    rw [desc] at rest
    obtain ⟨_,bad⟩ := DescriptorScripts.guard_then.mp rest
    cases bad
  | some d =>
    rw [desc] at rest
    cases d with
    | data => cases rest; exact ⟨_,.own node desc,.data⟩
    | accessor => cases rest

theorem absent (ok : peek h i x = some none) :
    Search h i (key x) 1 none ∧
    Get inert h i (key x) (.object i) 1 (.normal .undef,h) := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  suffices s : Search h i (key x) 1 none from ⟨s,_,s,.absent⟩
  cases desc : o.own (key x) with
  | some d => rw [desc] at rest; cases d <;> cases rest
  | none =>
    rw [desc] at rest
    obtain ⟨clean,_⟩ := DescriptorScripts.guard_then.mp rest
    cases parent : o.prototype with
    | none => exact .missing node desc parent
    | some => rw [parent] at clean; cases clean

def access (h : World) (i : ObjectId) (x : String) : Option V := do
  return (← peek h i x).getD .undef

theorem accessed (ok : access h i x = some v) :
    Get inert h i (key x) (.object i) 1 (.normal v,h) := by
  obtain ⟨result,step,rest⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | none => cases rest; exact (absent step).2
  | some => cases rest; exact found step

def property (h : World) (x : String) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set inert h globalId (key x) v (.object globalId) 1 | none
  return t

theorem property_iff : property h x v = some t ↔
    Set inert h globalId (key x) v (.object globalId) 1 (.normal true,t) := by
  constructor
  · intro ok
    obtain ⟨⟨r,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal b => cases b <;> cases rest; exact set_iff.mpr made
    | _ => cases rest
  · intro ok
    rw [property,set_iff.mp ok]
    rfl

def declare (h : World) (x : String) : Option World := do
  let o ← h.node globalId
  match o.own (key x) with
  | some (.data _ true true false) => return h
  | some _ => none
  | none => do
    let t ← (Env.mk o []).declare (.script false) (key x) .variable
    return h.setNode globalId t.target

def assignVar (h : World) (x : String) (v : V) : Option World := do
  let o ← h.node globalId
  let t ← (Env.mk o []).assign (.script false) (key x) v
  return h.setNode globalId t.target

theorem hoisted (strict : Bool) (ok : declare h x = some t) :
    ∃ o, h.node globalId = some o ∧
      ((∃ v, o.own (key x) = some (varProperty v) ∧ t = h) ∨
        ∃ env, (Env.mk o []).declare (.script strict) (key x) .variable = some env ∧
          t = h.setNode globalId env.target) := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  refine ⟨o,node,?_⟩
  cases d : o.own (key x) with
  | none =>
    rw [d] at rest
    obtain ⟨env,made,out⟩ := Assign.bind_some_iff.mp rest
    cases out
    exact .inr ⟨env,made,rfl⟩
  | some desc =>
    rw [d] at rest
    cases desc with
    | accessor => cases rest
    | data w a b c =>
      cases a <;> cases b <;> cases c <;> cases rest
      exact .inl ⟨w,rfl,rfl⟩

theorem assigned (strict : Bool) (ok : assignVar h x v = some t) :
    ∃ o env, h.node globalId = some o ∧
      (Env.mk o []).assign (.script strict) (key x) v = some env ∧
      t = h.setNode globalId env.target := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨env,made,out⟩ := Assign.bind_some_iff.mp rest
  cases out
  refine ⟨o,env,node,?_,rfl⟩
  unfold Env.assign at made ⊢
  cases own : o.own (key x) with
  | none => rw [own] at made; exact made
  | some d =>
    rw [own] at made
    cases d with
    | accessor => exact made
    | data _ a b c => cases a <;> cases b <;> cases c <;> exact made

end JsProof.Test262.DynamicLookup
