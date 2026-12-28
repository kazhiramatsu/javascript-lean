import Test262GeneratorMetaExceptions
import ObjectRules
import Test262ReturnFlowCall

/-!
ECMA-262 edition 16 sections 10.2.2, 10.1.13 and 10.1.14. Generic base-constructor rule over ordinary prototype reads. Allocation uses the state returned by the getter. Throwing reads stop before allocation. A normal primitive return selects the fresh receiver, and a returned object replaces it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)

namespace Base

variable {S : Type}

/-- Body receives the just-created receiver and the post-allocation heap.
The call itself has already discharged explicit returns and fallthrough.
The supplied fallback is %Object.prototype% of the newTarget's Realm. -/
abbrev Body (S : Type) := ObjectId → Heap S → Option (Outcome S V)

def choose (fallback : ObjectId) : V → ObjectId
  | .object i => i
  | _ => fallback

def fresh (fallback : ObjectId) (proto : V) : Object :=
  {prototype := some (choose fallback proto)}

def result (receiver : ObjectId) : V → V
  | .object i => .object i
  | _ => .object receiver

def resume (body : Body S) (fallback : ObjectId) (proto : V) (h : Heap S) :
    Option (Outcome S V) := do
  let (i,t) := h.allocate (fresh fallback proto)
  let out ← body i t
  pure (out.map (result i))

def construct (call : Calls S) (body : Body S) (fallback target : ObjectId) (fuel : Nat)
    (h : Heap S) : Option (Outcome S V) := do
  let found ← Objects.get call h target (key "prototype") (.object target) fuel
  found.bind (resume body fallback)

inductive Constructed (call : Calls S) (body : Body S) (fallback target : ObjectId) (fuel : Nat)
    (h : Heap S) : Outcome S V → Prop
  | refused : Get call h target (key "prototype") (.object target) fuel (.typeError,t) →
      Constructed call body fallback target fuel h (.typeError,t)
  | thrown : Get call h target (key "prototype") (.object target) fuel (.throwValue ex,t) →
      Constructed call body fallback target fuel h (.throwValue ex,t)
  | entered : Get call h target (key "prototype") (.object target) fuel (.normal value,t) →
      t.allocate (fresh fallback value) = (i,u) →
      body i u = some out →
      Constructed call body fallback target fuel h (out.map (result i))

variable {call : Calls S} {body : Body S} {fallback target : ObjectId} {fuel : Nat}
  {h : Heap S} {out : Outcome S V}

theorem construct_iff : construct call body fallback target fuel h = some out ↔
    Constructed call body fallback target fuel h out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,get,ok⟩ := unpack ok
    have read := Objects.get_iff.mpr get
    cases c with
    | typeError => cases ok; exact .refused read
    | throwValue ex => cases ok; exact .thrown read
    | normal proto =>
      obtain ⟨_,ran,done⟩ := unpack ok
      cases done
      exact .entered read rfl ran
  · intro ok
    cases ok with
    | refused get | thrown get => exact repack (Objects.get_iff.mp get) rfl
    | entered get allocated invoked =>
      refine repack (Objects.get_iff.mp get) ?_
      change resume _ _ _ _ = _
      rw [resume,allocated]
      exact repack invoked rfl

theorem Constructed.deterministic {other} (x : Constructed call body fallback target fuel h out)
    (y : Constructed call body fallback target fuel h other) : out = other :=
  Option.some.inj ((construct_iff.mpr x).symm.trans (construct_iff.mpr y))

theorem getter_fault {ex t}
    (hit : Get call h target (key "prototype") (.object target) fuel (.throwValue ex,t))
    (body : Body S) (fallback : ObjectId) :
    construct call body fallback target fuel h = some (.throwValue ex,t) :=
  construct_iff.mpr (.thrown hit)

theorem entered_at {proto t i u}
    (allocated : Heap.allocate (S := S) t (fresh fallback proto) = (i,u)) :
    t.node i = none ∧ u.node i = some (fresh fallback proto) ∧
    ∀ j o, t.node j = some o → u.node j = some o := by
  cases allocated
  exact ⟨Heap.allocate_fresh t (fresh fallback proto),Heap.node_allocate t (fresh fallback proto),
    fun _ _ ok => Heap.allocate_preserves ok (fresh fallback proto)⟩

theorem returned_object {t proto i u j w}
    (read : Get call h target (key "prototype") (.object target) fuel (.normal proto,t))
    (allocated : t.allocate (fresh fallback proto) = (i,u))
    (ran : body i u = some (.normal (.object j),w)) :
    Constructed call body fallback target fuel h (.normal (.object j),w) :=
  .entered read allocated ran

theorem returned_primitive {t proto i u x w}
    (read : Get call h target (key "prototype") (.object target) fuel (.normal proto,t))
    (allocated : t.allocate (fresh fallback proto) = (i,u))
    (ran : body i u = some (.normal (.primitive x),w)) :
    Constructed call body fallback target fuel h (.normal (.object i),w) :=
  .entered read allocated ran

theorem body_fault {t proto i u ex w}
    (read : Get call h target (key "prototype") (.object target) fuel (.normal proto,t))
    (allocated : t.allocate (fresh fallback proto) = (i,u))
    (ran : body i u = some (.throwValue ex,w)) :
    Constructed call body fallback target fuel h (.throwValue ex,w) :=
  .entered read allocated ran

def discharge (r : Except V V) : Objects.Completion V :=
  match r with
  | .ok v => .normal v
  | .error ex => .throwValue ex

def returned (code : ObjectId → TryFlow.Action (Heap S) V) : Body S := fun i s => do
  let (r,t) ← ReturnFlow.invoke .undef (code i) s
  pure (discharge r,t)

theorem returned_iff {i s code} :
    returned code i s = some out ↔
    ∃ r, ReturnFlow.Invocation .undef (code i) s r out.2 ∧ out.1 = discharge r := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨_,ReturnFlow.invoke_iff.mp ran,rfl⟩
  · rintro ⟨r,invoked,result⟩
    exact repack (ReturnFlow.invoke_iff.mpr invoked) (by change some (discharge r,out.2) = some out; rw [← result])

end Base

end JsProof.Test262.FunctionNew
