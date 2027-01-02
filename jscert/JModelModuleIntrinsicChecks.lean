import JModelModuleIntrinsicCreate
import JModelModuleLogic

/-!
Query the resulting heap in source order. Inspecting constructor,
prototype and method identity precedes the three own-property checks.
The same rule applies to arbitrary heaps, including lookup failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IntrinsicChecks
open Test262 Test262.DynamicIntrinsic
open IntrinsicHeap (Code)
open DynamicActive (Batch)
open Flow (Runs)
open Flow.Linear (machine effect fetch)
variable {A B : Type} {h t : Heap} {b c : Batch} {saved obj : Nat}

def ask (field : Heap → Option A) (k : A → Code B) : Code B :=
  .read fun (h,_) => fetch (field h) k

theorem ask_eq (field : Heap → Option A) (k : A → Code B) (h : Heap) (b : Batch) :
    effect (ask field k) (h,b) = (field h >>= fun a => effect (k a) (h,b)) :=
  Flow.Linear.lookup _ _ _

def field (obj : Nat) (name : String) : Heap → Option Nat :=
  fun h => objectRead h obj name

def method (saved obj : Nat) (m : Method) (k : Bool → Code B) : Code B :=
  ask (field obj m.field) fun actual =>
    ask (field saved "prototype") fun proto =>
      ask (field proto m.field) fun expected => k (decide (actual = expected))

theorem method_eq (saved obj : Nat) (m : Method) (k : Bool → Code B) (h : Heap) (b : Batch) :
    effect (method saved obj m k) (h,b) =
      (compareMethod h saved obj m >>= fun ok => effect (k ok) (h,b)) := by
  unfold method compareMethod
  iterate 3
    rw [ask_eq,ModuleLogic.assoc]
    refine ModuleLogic.transition rfl ?_
    intro value
  rfl

def audit (saved obj : Nat) : Code (List Bool) :=
  ask (field obj "constructor") fun ctor =>
    ask (fun h => getPrototype h obj) fun actual =>
      ask (field saved "prototype") fun expected =>
        method saved obj .thenFn fun t =>
          method saved obj .catchFn fun c =>
            method saved obj .finallyFn fun f =>
              ask (fun h => hasOwn h obj .thenFn) fun a =>
                ask (fun h => hasOwn h obj .catchFn) fun b =>
                  ask (fun h => hasOwn h obj .finallyFn) fun d =>
                    .done [decide (ctor = saved),decide (actual = expected),t,c,f,!a,!b,!d]

theorem audit_eq (h : Heap) (b : Batch) :
    effect (audit saved obj) (h,b) =
      (assertions h saved obj >>= fun flags => some (flags,h,b)) := by
  unfold audit assertions
  iterate 9
    first | rw [ask_eq] | rw [method_eq]
    rw [ModuleLogic.assoc]
    refine ModuleLogic.transition rfl ?_
    intro value
  rfl

theorem audit_iff {flags : List Bool} :
    Runs machine (audit saved obj) (h,b) flags (t,c) ↔
      assertions h saved obj = some flags ∧ h = t ∧ b = c := by
  rw [Flow.Linear.runs_iff,audit_eq]
  cases assertions h saved obj with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩
  | some xs =>
    exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl,rfl⟩,
      fun ⟨eq,x,y⟩ => by cases eq; cases x; cases y; rfl⟩

def execute (p : DynamicIntrinsic.Program) : Code (List Bool) :=
  (IntrinsicCreate.beginImport p).bind fun (saved,obj,_) => audit saved obj

theorem script_iff {p : DynamicIntrinsic.Program} :
    Runs machine (execute p) (start,{}) [true,true,true,true,true,true,true,true] (h,b) ↔
      script p = some (.undef,b,h) := by
  rw [Flow.Linear.runs_iff,execute,Flow.Linear.sequence,Flow.Linear.runs_iff.mp
    (IntrinsicCreate.opened p),Option.bind_eq_bind,Option.bind_some,audit_eq,observed.success,
    DynamicIntrinsic.script,(DynamicIntrinsic.intrinsic p).1,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [observed.success]
  exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

end JsProof.JSCert.Registered.IntrinsicChecks
