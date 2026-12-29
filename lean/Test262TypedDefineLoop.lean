import Test262TypedDefineRun
import ObjectArrayDenseTrace

/-!
A dense key list is consumed with the native Array.prototype.forEach
operation. Each invocation carries all four fresh receivers in source
order. Their descriptors stay local to that invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)

open TypedRange (Sequence sequence)
open JsProof.Objects.ArrayCallback

def body (k : Family) (q : Key) :=
  loopStyles.all fun s => preserves k s q

def groups (k : Family) := refs.all (body k)

def callback (k : Family) : V → Bool
  | .primitive (.text t) => body k (.string t)
  | _ => false

def arguments := refs.map EnvValue

def heap : Heap Unit := ⟨[Dense.buffer (some 1) arguments,{},{}],()⟩

def CallsEach (k : Family) :=
  ∀ call, ArrayCallback.Executes (Dense.ops call 2 (callback k)) heap (Dense.request 0 2)
    ⟨.normal .undef,heap,Dense.events 0 2 0 arguments⟩

theorem each {k : Family} (ok : groups k = true) : CallsEach k := by
  intro call
  refine Dense.executes (xs:=arguments) (proto:=some 1) call 2 rfl (by decide) ?_
  exact ok

def Repeated (k : Family) (e : Element) (f : Factory) :=
  CallsEach k ∧ Sequence (fun q => Sequence (fun s => Observed k s q e f) loopStyles) refs

theorem repeated {k : Family} {flags : Features} {half : Bool} {e : Element} {f : Factory}
    (family : k ≠ .all) (env : Environment flags) (ctor : e ∈ k.elements half)
    (used : f ∈ selected .namedData flags) (ok : groups k = true) : Repeated k e f := by
  refine ⟨each ok,sequence fun q member => sequence fun s inLoop => ?_⟩
  have check := (checked_all _ _).mp ((checked_all _ _).mp ok q member) s inLoop
  have common : s.loop = true ∧ s.onlyFixed = true := by
    simp only [loopStyles,List.mem_cons,List.not_mem_nil,or_false] at inLoop
    rcases inLoop with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  have sel : selected s flags = selected .namedData flags := by
    rw [selected,common.2];rfl
  have name : available s q := by
    rw [available,common.1,ite_eq_left rfl]
    exact member
  exact observed (flags:=flags) family env ctor (by rw [sel];exact used) name check
end JsProof.Test262.TypedDefine
