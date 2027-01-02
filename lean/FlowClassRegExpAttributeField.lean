import FlowClassRegExpClosureCreated
import Test262RegExpAttributes

/-! The descriptor is allocated before evaluating its value. Fresh getters
    are registered once. Named getters reuse the actual live function. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpAttributes.AttributeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine fetch sequence Confirms expectTrue)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V allocate)
open RegExpClosures (Frame Base Body Request top localVar write read_back)
open RegExpClosures.ClosureFlow (ScriptCode heap function function_effect construct construct_iff
  value value_effect fetch_iff)
open RegExpMatch.AccessFlow (path path_effect resolves assign)
open PrimitiveHome (key)
open Values (Text)

def item : Attribute → ScriptCode (Key × V)
  | .data d => .done (key "value",.primitive d)
  | .getter b => (function b).bind fun i => .done (key "get",.object i)
  | .named ref => .read fun x => fetch (Base.id top x.heap (.named ref)) fun i =>
    fetch (x.method i) fun _ => .done (key "get",.object i)

theorem item_iff {attr x k v t} :
    Runs machine (item attr) x (k,v) t ↔ Field x attr k v t := by
  constructor
  · intro ran
    cases attr with
    | data => cases ran; exact .data
    | getter b =>
      obtain ⟨_,_,created,done⟩ := Runs.bind_iff.mp ran
      cases done
      have ok := RegExpClosures.ClosureFlow.allocates created
      rw [Flow.Linear.runs_iff,function_effect,Option.some.injEq] at created
      exact .getter created ok.2.2
    | named ref =>
      obtain ⟨_,lookup,rest⟩ := fetch_iff.mp (Runs.read_iff.mp ran)
      obtain ⟨_,fn,done⟩ := fetch_iff.mp rest
      cases done
      exact .named lookup fn
  intro got
  cases got with
  | data => exact .done
  | getter fresh =>
    exact .bind (Flow.Linear.runs_iff.mpr (by rw [function_effect,fresh])) .done
  | named lookup fn =>
    exact Runs.read_iff.mpr (fetch_iff.mpr ⟨_,lookup,fetch_iff.mpr ⟨_,fn,.done⟩⟩)

def descriptorPlan (attr : Attribute) : ScriptCode ObjectId :=
  (heap.embed (allocate (proto 0))).bind fun j =>
  (item attr).bind fun (k,v) => .read fun y =>
    .write {y with heap := y.heap.setNode j (proto 0 [(k,.fresh v)])} (.done j)

theorem descriptor_iff {attr x j t} :
    Runs machine (descriptorPlan attr) x j t ↔ Described x attr j t := by
  constructor
  · intro ran
    obtain ⟨i,frame,fresh,next⟩ := Runs.bind_iff.mp ran
    obtain ⟨u,created,rfl⟩ := heap.frame.mp fresh
    obtain ⟨⟨k,v⟩,y,got,last⟩ := Runs.bind_iff.mp next
    have done := Runs.write_iff.mp (Runs.read_iff.mp last)
    cases done
    have eq : x.heap.allocate (proto 0) = (j,u) := Option.some.inj (Flow.Linear.runs_iff.mp created)
    have absent := x.heap.allocate_fresh (proto 0)
    rw [eq] at absent
    exact ⟨u,k,v,y,eq,absent,item_iff.mp got,rfl⟩
  rintro ⟨_,k,v,_,fresh,_,got,rfl⟩
  exact .bind (heap.frame.mpr ⟨_,Flow.Linear.runs_iff.mpr (congrArg some fresh),rfl⟩)
    (.bind (item_iff.mpr got) (Runs.read_iff.mpr (Runs.write_iff.mpr .done)))

end JsProof.Test262.RegExpAttributes.AttributeFlow
