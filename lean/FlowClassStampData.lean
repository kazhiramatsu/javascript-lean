import FlowClassFreshReference
import FlowClassStampWorld
import Test262ClassStampObserve

/-! The public data reads use the same no-call profile as
    ordinary class factories. A successful primitive read is transparent. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

variable {w t : World} {r : ObjectId} {label : String} {d : Datum}

def readData (r : ObjectId) (label : String) : Task Datum :=
  body (Flow.ObjectEffect.normal (FreshFlow.load r label) .done)

theorem readData_iff :
    Runs machine (readData r label) w d t ↔
      Stamp.readData w.heap r label = some d ∧ w = t := by
  rw [readData,body_iff]
  constructor
  · rintro ⟨h,ran,rfl⟩
    obtain ⟨_,_,input,last⟩ := Flow.ObjectEffect.normal_iff.mp ran
    cases last
    have ok : Fresh.loadData w.heap r label = some (.normal d,h) := FreshFlow.load_iff.mp input
    rw [Fresh.loadData] at ok
    obtain ⟨k,found,ok⟩ := splitBind ok
    obtain ⟨⟨status,u⟩,read,ok⟩ := splitBind ok
    cases status with
    | normal v =>
      cases v <;> cases ok
      have eq := (FreshFlow.transparent_get read).1
      rw [Stamp.readData,found]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      unfold Stamp.noCalls
      unfold Fresh.noCalls at read
      rw [read]
      cases eq
      exact ⟨rfl,rfl⟩
    | _ => cases ok
  · rintro ⟨ok,rfl⟩
    rw [Stamp.readData] at ok
    obtain ⟨k,found,ok⟩ := splitBind ok
    obtain ⟨⟨status,u⟩,read,ok⟩ := splitBind ok
    cases status with
    | normal v =>
      cases v <;> cases ok
      have eq := (FreshFlow.transparent_get (h := w.heap) (k := k) (id := r)
        (fuel := w.heap.nodes.length) read).1
      cases eq
      refine ⟨w.heap,Flow.ObjectEffect.normal_iff.mpr
        ⟨d,w.heap,FreshFlow.load_iff.mpr ?_,.done⟩,rfl⟩
      dsimp only [Fresh.loadData]
      rw [found]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      unfold Stamp.noCalls at read
      unfold Fresh.noCalls
      rw [read]; rfl
    | _ => cases ok

def assign (target label : String) (d : Datum) : Task Unit :=
  fetch (fun w => lookup target w.heap.extra.locals) fun id =>
  fetch (fun _ => nameKey label) fun k =>
  .read fun w =>
  match lookup id w.routes with
  | some _ => .blocked "assignment through proxy"
  | none => body (Flow.ObjectEffect.normal (Flow.ObjectEffect.lift fun h =>
    Objects.set Stamp.noCalls h id k (.primitive d) (.object id) h.nodes.length) fun
    | true => .done ()
    | false => .blocked "property assignment failed")

theorem assign_iff {target : String} :
    Runs machine (assign target label d) w () t ↔ Assigned w target label d t := by
  rw [assign,fetch_iff]
  constructor
  · rintro ⟨id,localRef,rest⟩
    obtain ⟨k,named,rest⟩ := fetch_iff.mp rest
    rw [Runs.read_iff] at rest
    cases route : lookup id w.routes with
    | some => rw [route] at rest; cases rest
    | none =>
      rw [route] at rest
      obtain ⟨h,run,rfl⟩ := body_iff.mp rest
      obtain ⟨flag,_,called,last⟩ := Flow.ObjectEffect.normal_iff.mp run
      cases flag <;> cases last
      exact ⟨id,k,h,localRef,named,route,Objects.set_iff.mpr (Runs.action_iff.mp called),rfl⟩
  · rintro ⟨id,k,h,localRef,named,route,set,rfl⟩
    refine ⟨id,localRef,fetch_iff.mpr ⟨k,named,.read ?_⟩⟩
    rw [route]
    exact body_iff.mpr ⟨_,Flow.ObjectEffect.normal_iff.mpr
      ⟨true,_,Runs.action_iff.mpr (Objects.set_iff.mp set),.done⟩,rfl⟩

end JsProof.Test262.Classes.StampFlow
