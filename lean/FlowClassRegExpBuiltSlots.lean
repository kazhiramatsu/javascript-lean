import FlowClassRegExpEntry
import Test262RegExpBuilt

/-! Only the constructor's actual return can install the slot
    environment used by the following reads. Its index must be the
    ordinary object initialized with positive zero. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBuilt.BuiltFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open RegExpDisplay (Render)
open Values (Datum)
open RegExpObservation (Field)
open RegExpCoercion (Invocation)
open RegExpCoercion.CoerceFlow (construct construct_iff)
open StringScripts (World)
open StringScripts.StringFlow (Code V)

def capture : Objects.Completion RegExpMatchAll.Matcher → Code Built
  | .normal ⟨i,some s,some f⟩ => .read fun h =>
      if h.node i = some StringFlags.literal then .done ⟨i,⟨s,f⟩,h⟩
      else .blocked "unexpected initialized object"
  | _ => .blocked "no initialized regular expression"

theorem capture_iff {out h b t} :
    Runs machine (capture out) h b t ↔
      out = .normal b.matcher ∧ b.heap = h ∧ b.heap = t ∧
        b.heap.node b.id = some StringFlags.literal := by
  constructor
  · intro hit
    unfold capture at hit
    split at hit
    · rw [Runs.read_iff] at hit
      split at hit
      next valid => cases hit; exact ⟨rfl,rfl,rfl,valid⟩
      next => cases hit
    · cases hit
  rintro ⟨rfl,rfl,rfl,node⟩
  obtain ⟨i,⟨s,f⟩,h⟩ := b
  change Runs machine (capture (.normal ⟨i,some s,some f⟩)) h ⟨i,⟨s,f⟩,h⟩ h
  change h.node i = some StringFlags.literal at node
  rw [capture,Runs.read_iff,ite_eq_left node]
  exact .done

def make (x : Invocation) : Code Built := (construct x).bind capture

theorem make_iff {x b t} :
    Runs machine (make x) (RegExpCoercion.initial x) b t ↔ Created x b ∧ b.heap = t := by
  rw [make,Runs.bind_iff]
  constructor
  · rintro ⟨out,h,ran,done⟩
    obtain ⟨rfl,rfl,eq,node⟩ := capture_iff.mp done
    obtain ⟨a,ready,called⟩ := construct_iff.mp ran
    have info : Origin a b := RegExpInputs.origin called
    exact ⟨⟨⟨a,ready,called,info⟩,compiled info,node⟩,eq⟩
  rintro ⟨⟨⟨a,ready,called,_⟩,_,node⟩,rfl⟩
  exact ⟨_,_,construct_iff.mpr ⟨a,ready,called⟩,capture_iff.mpr ⟨rfl,rfl,rfl,node⟩⟩

end JsProof.Test262.RegExpBuilt.BuiltFlow
