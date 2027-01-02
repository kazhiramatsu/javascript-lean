import FlowClassOrdinarySet
import JModelArrayLengthEffects
import FlowObjectAccept
import FlowLinearGuard
import Test262ArrayCoercionStage

/-!
Resolve a borrowed method on the actual prototype chain, preserving
the original receiver. The inert invocation policy rules out getters
as a source of object identities. A failed write cannot continue.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayConversionVM
open Objects Test262
open Test262.GeneratorMeta (V num key)
open Test262.ArrayCoercion (Memory Book inert initial arrayProto src Mode Started)
open ArrayLengthVM (fire dispatched)
open Flow.Linear (Code effect machine require require_iff fetch)
open Flow.ObjectEffect (normal normal_iff)
open Flow (Runs)
open Iteration
abbrev Job (A : Type) := Code Memory (Objects.Completion A)
variable {h t : Memory} {i j : ObjectId} {k : Key} {v : V} {m : Mode}

def get (i : ObjectId) (k : Key) (self : V) : Job V :=
  .read fun h => Flow.OrdinaryAccess.get (fire inert) i k self h.nodes.length

theorem gets (i k self h) :
    effect (get i k self) h = Objects.get inert h i k self h.nodes.length := by
  rw [get,effect]
  exact Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.get_iff (dispatched inert) i k self h.nodes.length) h

def put (i : ObjectId) (k : Key) (v : V) : Job Bool :=
  .read fun h => Flow.OrdinaryAccess.set (fire inert) i k v (.object i) h.nodes.length

theorem puts (i k v h) :
    effect (put i k v) h = Objects.set inert h i k v (.object i) h.nodes.length := by
  rw [put,effect]
  exact Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.set_iff (dispatched inert) i k v (.object i) h.nodes.length) h

def assign (i : ObjectId) (k : Key) (v : V) : Code Memory Unit :=
  normal (put i k v) fun ok => require (ok = true) (.done ())

theorem assigned : Runs machine (assign i k v) h () t ↔
    Objects.Set inert h i k v (.object i) h.nodes.length (.normal true,t) := by
  rw [assign,normal_iff,Objects.set_iff]
  constructor
  · rintro ⟨ok,u,write,proof⟩
    obtain ⟨rfl,done⟩ := require_iff.mp proof
    cases done
    rw [Flow.Linear.runs_iff,puts] at write
    exact write
  · intro hit
    refine ⟨true,t,?_,require_iff.mpr ⟨rfl,.done⟩⟩
    rw [Flow.Linear.runs_iff,puts]
    exact hit

theorem assignment : ArrayCoercion.set h i k v = some t ↔ Runs machine (assign i k v) h () t := by
  rw [assigned]
  refine ⟨ArrayCoercion.set_rule,fun step => ?_⟩
  rw [ArrayCoercion.set,Objects.set_iff.mp step]
  rfl

theorem object_method :
    Get inert h i k (.object i) h.nodes.length (.normal (.object j),t) ↔
      Indexed.read h i k = some (.object j) ∧ h = t := by
  constructor
  · rintro ⟨hit,path,read⟩
    rw [Indexed.read,search_iff.mp path]
    cases hit with
    | none => cases read
    | some found =>
      obtain ⟨_,d⟩ := found
      cases d with
      | data => cases read; exact ⟨rfl,rfl⟩
      | accessor g => cases g <;> cases read
  · rintro ⟨seen,rfl⟩; exact Indexed.get_data seen inert

def method (i : ObjectId) (k : Key) (j : ObjectId) : Code Memory Unit :=
  normal (get i k (.object i)) fun fn => require (fn = .object j) (.done ())

theorem method_iff : Runs machine (method i k j) h () t ↔
    Indexed.read h i k = some (.object j) ∧ h = t := by
  rw [method,normal_iff,← object_method]
  constructor
  · rintro ⟨fn,u,read,test⟩
    obtain ⟨rfl,done⟩ := require_iff.mp test
    cases done
    rw [Flow.Linear.runs_iff,gets] at read
    exact Objects.get_iff.mpr read
  · intro read
    refine ⟨.object j,t,?_,require_iff.mpr ⟨rfl,.done⟩⟩
    rw [Flow.Linear.runs_iff,gets]
    exact Objects.get_iff.mp read

def enter : Mode → Code Memory Unit
  | .borrowed op =>
    (method arrayProto (key op.name) op.id).bind fun _ =>
      assign src (key op.name) (.object op.id)
  | .separator xs =>
    fetch (Arrays.construct (some arrayProto) (xs.map num)) fun a =>
      .read fun h => .write (h.setNode src a) (.done ())
  | .items => .done ()

theorem enter_iff : Runs machine (enter m) initial () t ↔ Started m t := by
  constructor
  · intro run
    cases m with
    | borrowed =>
      obtain ⟨⟨⟩,u,select,store⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨seen,rfl⟩ := method_iff.mp select
      exact .borrowed (Indexed.get_data seen inert) (assigned.mp store)
    | separator xs =>
      rw [enter,Flow.Linear.runs_iff,Flow.Linear.lookup] at run
      obtain ⟨a,made,last⟩ := Assign.bind_some_iff.mp run
      cases last
      exact .sequence (Arrays.construct_iff.mp made)
    | items => cases run; exact .items
  · intro ok
    cases ok with
    | borrowed seen store =>
      exact Flow.Runs.bind_iff.mpr ⟨(),_,method_iff.mpr (object_method.mp seen),assigned.mpr store⟩
    | sequence made =>
      rw [enter,Arrays.construct_iff.mpr made]
      exact Flow.Linear.runs_iff.mpr rfl
    | items => exact .done

theorem started_iff : ArrayCoercion.start m = some t ↔ Runs machine (enter m) initial () t := by
  rw [enter_iff]
  refine ⟨ArrayCoercion.started,?_⟩
  intro ok
  cases ok with
  | borrowed seen store =>
    rw [ArrayCoercion.start,(object_method.mp seen).1]
    dsimp only [Bind.bind,Option.bind]
    rw [decide_eq_true (Eq.refl _)]
    exact assignment.mpr (assigned.mpr store)
  | sequence made =>
    rw [ArrayCoercion.start,ArrayCoercion.arrayObject,Arrays.construct_iff.mpr made]
    rfl
  | items => rfl

end JsProof.JSCert.Registered.ArrayConversionVM
