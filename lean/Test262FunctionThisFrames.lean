import Test262FunctionThisRealm

/-! The invocation part of return-this and return-this-instanceof
functions. Parameters are empty, so the list is evaluated but cannot
change the receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionThis
open Objects
open ForwardFailure (Home)
open DescriptorScripts (Store V)
open Values (Datum)

inductive Argument where
  | literal (v : Datum)
  | object
  deriving Repr, Lean.ToExpr

def input (h : Store) : Argument → V × Store
  | .literal v => (.primitive v,h)
  | .object =>
    let (i,t) := h.allocate { prototype := some (proto .here .object) }
    (.object i,t)

structure Expression where
  arrayLike : Bool
  arg : Argument
  deriving Repr, Lean.ToExpr

def request (e : Expression) : FunctionDispatch.Request :=
  if e.arrayLike then .apply (.object (array .here)) else .call []

def enter (r : Home) (strict : Bool) : FunctionDispatch.Invoke DescriptorScripts.State :=
  fun h _ x _ => do
    let (v,t) ← ArrayCallback.bindThis (box r) (global r) strict h x
    return (.normal v,t)

def call (r : Home) (strict : Bool) (h : Store) (e : Expression) :=
  let (x,s) := input h e.arg
  FunctionDispatch.run (fun _ i => i == target) arrayArgs (enter r strict) s x
    (request e) (.object target)

def Bound (r : Home) (strict : Bool) (h : Store) (e : Expression) (v : V) (t : Store) :=
  ∃ x s vs, input h e.arg = (x,s) ∧
    FunctionDispatch.collect arrayArgs s (request e) = some (.normal vs,s) ∧
    ArrayCallback.BindsThis (box r) (global r) s strict x v t

theorem entered {r strict h e v t} (ok : call r strict h e = some (.normal v,t)) :
    Bound r strict h e v t := by
  unfold call at ok
  cases step : input h e.arg with
  | mk x s =>
    rw [step] at ok
    obtain ⟨_,vs,u,_,_,args,invoke⟩ := FunctionDispatch.normal_iff.mp ok
    have same : u = s := by
      unfold request at args
      split at args
      · exact (array_read args).1
      · cases args; rfl
    cases same
    obtain ⟨⟨_,_⟩,bound,eq⟩ := Assign.bind_some_iff.mp invoke
    cases eq
    exact ⟨x,s,vs,step,args,ArrayCallback.bindThis_iff.mp bound⟩

theorem strict_preserves {r h e v t} (ok : Bound r true h e v t) : input h e.arg = (v,t) := by
  obtain ⟨x,s,_,first,_,bound⟩ := ok
  have exactValue := ArrayCallback.bindThis_iff.mpr bound
  rw [ArrayCallback.strict_this] at exactValue
  exact first.trans (Option.some.inj exactValue)

theorem nullish_from_home {r h e v t} (ok : Bound r false h e v t)
    (nullish : e.arg = .literal .null ∨ e.arg = .literal .undef) :
    v = .object (global r) ∧ t = h := by
  obtain ⟨x,s,_,first,_,bound⟩ := ok
  rcases nullish with eq | eq <;> rw [eq] at first <;> cases first <;>
    have step := ArrayCallback.bindThis_iff.mpr bound <;> cases step <;> exact ⟨rfl,rfl⟩

theorem original_object {r h e v t} (ok : Bound r false h e v t) (arg : e.arg = .object) :
    input h .object = (v,t) := by
  obtain ⟨x,s,_,first,_,bound⟩ := ok
  rw [arg] at first
  cases first
  have step := ArrayCallback.bindThis_iff.mpr bound
  rw [ArrayCallback.object_this] at step
  exact Option.some.inj step

theorem fresh_primitive {r h e v t d} (ok : Bound r false h e v t)
    (arg : e.arg = .literal d) (canBox : ArrayCallback.boxable (.primitive d) = true) :
    ∃ i o, v = .object i ∧ Assign.wrapper (wrapperProto r) (.primitive d) = some o ∧
      h.node i = none ∧ t.node i = some o := by
  obtain ⟨x,s,_,first,_,bound⟩ := ok
  rw [arg] at first
  cases first
  obtain ⟨i,o,eq,wrapping,fresh,node,_⟩ := ArrayCallback.wrapper_fresh canBox bound
  exact ⟨i,o,eq,wrapping,fresh,node⟩

end JsProof.Test262.FunctionThis
