import JModelIteratorFactoryCapture

/-!
Direct tests demand the receiver before the argument and then resolve the method on the resulting heap. Require a genuine TypeError and reject the poison marker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFactories
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom hooks context)
open IteratorPlan (Apply iterProto)
open Test262.IteratorBinding (Bound bindId bindKey)
open IteratorApply (dispatch dispatch_iff)
open IteratorDense (value value_iff)
variable {a : Apply} {s u z : IteratorApply.Env} {v : V} {b : Bound}
  {short wanted exactSlot : Bool} {x y : Atom} {ex : Option Bool}
open Test262.IteratorBinding (Direct error_is)
open GeneratorMeta (guarded)

def Reject (body : Code Memory (Objects.Completion V)) (h : Memory) (wanted : Bool) (t : Memory) :=
  Ends body h .typeError t ∧ (data t).invalid = false ∧ wanted = true

def Call (fixed : Bool) (s : IteratorApply.Env) (a : Apply) (x y : Atom) (wanted : Bool)
    (z : IteratorApply.Env) :=
  ∃ i t v u h,
    Ends (value x) s (.object i) t ∧ Ends (value y) t v u ∧ inspect fixed u.heap i a.method ∧
    Reject (dispatch context 4 a.method (.object i) v none) u.heap wanted h ∧
    z = {u with heap := h}

theorem relaxed (ok : Call true s a x y wanted z) : Call false s a x y wanted z := by
  obtain ⟨i,t,v,u,h,self,arg,hit,rest⟩ := ok
  exact ⟨i,t,v,u,h,self,arg,accepts hit,rest⟩

theorem call_iff : Call false s a x y wanted z ↔ Direct s a x y wanted z := by
  constructor
  · rintro ⟨i,t,v,u,h,self,arg,hit,⟨ran,clean,yes⟩,last⟩
    exact ⟨i,t,v,u,(.typeError,h),value_iff.mp self,value_iff.mp arg,
      found.mp hit,dispatch_iff.mp ran,rfl,clean,yes,last⟩
  · rintro ⟨i,t,v,u,⟨exit,h⟩,self,arg,hit,ran,tag,clean,yes,last⟩
    cases tag
    exact ⟨i,t,v,u,h,value_iff.mpr self,value_iff.mpr arg,found.mpr hit,
      ⟨dispatch_iff.mpr ran,clean,yes⟩,last⟩

theorem observed (clean : (data h).invalid = false) :
    (guard ((Test262.IteratorBinding.error (.typeError,h) && true) = true) : Option Unit) = some () := by
  rw [show Test262.IteratorBinding.error (.typeError,h) = true by
    rw [Test262.IteratorBinding.error,clean]; rfl]
  rfl

theorem direct_iff :
    Call true s a x y wanted z ↔ Test262.IteratorBinding.direct s a x y wanted = some z := by
  constructor
  · rintro ⟨i,t,v,u,h,self,arg,hit,⟨ran,clean,rfl⟩,rfl⟩
    rw [relation,Flow.Linear.runs_iff,IteratorApply.dispatch_eq] at ran
    rw [Test262.IteratorBinding.direct,value_iff.mp self]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [value_iff.mp arg]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [resolve.mp hit,show (guard (true = true) : Option Unit) = some () from rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ran]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [observed clean]
    rfl
  · intro ok
    obtain ⟨⟨c,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal self =>
      cases self with
      | object i =>
        obtain ⟨⟨e,u⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
        cases e with
        | normal v =>
          obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨⟨exit,h⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨_,checked,eq⟩ := Assign.bind_some_iff.mp rest
          obtain ⟨yes,want⟩ := Bool.and_eq_true_iff.mp (guarded checked)
          obtain ⟨tag,clean⟩ := error_is yes
          cases tag
          cases eq
          exact ⟨i,t,v,u,h,value_iff.mpr first,value_iff.mpr second,resolve.mpr (guarded hit),
            ⟨dispatch_iff.mpr (IteratorInputs.dispatched ran),clean,want⟩,rfl⟩
        | _ => cases rest
      | _ => cases rest
    | _ => cases rest

end JsProof.JSCert.Registered.IteratorFactories
