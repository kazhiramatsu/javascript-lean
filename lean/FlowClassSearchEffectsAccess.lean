import FlowClassSearchEffectsProgram

/-! Invoke the selected closure on the original receiver, recording the
    call before any body operation. Unsupported bodies block the machine. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

def body (self : V) : Body → ResultCode V
  | .simple p => program self p
  | .object ms => (hooks SearchScripts.plain ms).bind fun v => .done (.normal v)
  | .install a k getter config rest =>
      (install ⟨a,k,.getter (.simple getter),config⟩).bind fun _ => program self rest

theorem body_effect (self b h) : effect (body self b) h = b.run h self := by
  cases b with
  | simple p => exact program_effect self p h
  | object ms => rw [body,sequence,hooks_effect,Body.run]; rfl
  | install a k getter config rest =>
    rw [body,Body.run]
    apply Flow.Linear.Gate.changed (install_effect _ _)
    intro t
    exact program_effect self rest t

def fire (id : ObjectId) (self : V) : ResultCode V :=
  .read fun h => fetch (findBody h id) fun b =>
    .write (note h id self) (body self b)

theorem fire_effect (id self h) : effect (fire id self) h = user h id self := by
  rw [fire,effect,user]
  apply Reads.visit
  intro b
  exact body_effect self b (note h id self)

def load (i : ObjectId) (k : Key) : ResultCode V :=
  .read fun h =>
  (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun hit =>
    match hit.map Found.descriptor with
    | none | some (.accessor none ..) => .done (.normal .undef)
    | some (.data v ..) => .done (.normal v)
    | some (.accessor (some id) ..) => fire id (.object i)

theorem load_effect (i k h) : effect (load i k) h = getProperty h i k := by
  rw [load,effect,getProperty]
  have located : Reads h (Flow.OrdinaryAccess.lookup i k h.nodes.length)
      (search h i k h.nodes.length) :=
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h
  apply located.then_do
  intro hit
  cases hit.map Found.descriptor with
  | none => rfl
  | some desc =>
    cases desc with
    | data => rfl
    | accessor get =>
      cases get with
      | none => rfl
      | some id => exact fire_effect id (.object i) h

theorem getter {h t : Realm} {i k owner id setter en conf out}
    (found : search h i k h.nodes.length =
      some (some ⟨owner,.accessor (some id) setter en conf⟩)) :
    Runs machine (load i k) h out t ↔
      ∃ b, findBody h id = some b ∧ Runs machine (body (.object i) b)
        (note h id (.object i)) out t := by
  rw [Flow.Linear.runs_iff,load_effect,getProperty,found]
  change user h id (.object i) = some (out,t) ↔ _
  rw [user,Option.bind_eq_bind,Assign.bind_some_iff]
  constructor
  · rintro ⟨b,hit,done⟩
    exact ⟨b,hit,by rw [Flow.Linear.runs_iff,body_effect]; exact done⟩
  · rintro ⟨b,hit,done⟩
    rw [Flow.Linear.runs_iff,body_effect] at done
    exact ⟨b,hit,done⟩

end JsProof.Test262.SearchEffects.HookFlow
