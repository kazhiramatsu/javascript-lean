import JModelArraySetterAction

/-! A simple getter can update a captured variable through a setter.
Object-returning and self-replacing closures retain the ordinary getter
interpreter. No missing result is turned into a successful read. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.SearchEffects (Body note findBody)
open Test262.SearchEffects.HookFlow (last last_effect)

def body (entries : Registry) (self : V) : Body → ResultCode V
  | .simple p => Flow.ObjectEffect.next (actions entries p.actions) fun _ => last self p.result
  | b => SearchEffects.HookFlow.body self b

def fire (entries : Registry) (id : ObjectId) (self : V) : ResultCode V :=
  .read fun h => fetch (findBody h id) fun b => .write (note h id self) (body entries self b)

theorem fire_effect (entries id self h) :
    effect (fire entries id self) h = SetterScripts.user entries h id self := by
  rw [fire,effect,SetterScripts.user]
  apply Reads.visit
  intro b
  rw [effect]
  cases b with
  | simple p =>
    rw [body,Flow.ObjectEffect.next]
    apply receiving (actions_effect entries p.actions (note h id self))
    intro out t
    cases out with
    | normal => exact last_effect self p.result t
    | _ => rfl
  | object | install =>
    dsimp only [body]
    exact SearchEffects.HookFlow.body_effect ..

def load (entries : Registry) (i : ObjectId) (k : Key) : ResultCode V :=
  .read fun h => (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun hit =>
    match hit.map Found.descriptor with
    | none | some (.accessor none ..) => .done (.normal .undef)
    | some (.data v ..) => .done (.normal v)
    | some (.accessor (some id) ..) => fire entries id (.object i)

theorem load_effect (entries i k h) :
    effect (load entries i k) h = SetterScripts.get entries h i k := by
  rw [load,effect,SetterScripts.get]
  have located : Reads h (Flow.OrdinaryAccess.lookup i k h.nodes.length)
      (search h i k h.nodes.length) :=
    effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h
  apply located.then_do
  intro hit
  cases hit.map Found.descriptor with
  | none => rfl
  | some d =>
    cases d with
    | data => rfl
    | accessor getter =>
      cases getter with
      | none => rfl
      | some id => exact fire_effect entries id (.object i) h

theorem load_get {out} (ran : Runs machine (load entries i k) h out t) :
    Get (SetterScripts.total entries) h i k (.object i) h.nodes.length (out,t) := by
  rw [runs_iff,load_effect] at ran
  exact SetterScripts.get_result ran

theorem getter {out owner id setter en conf}
    (found : search h i k h.nodes.length =
      some (some ⟨owner,.accessor (some id) setter en conf⟩)) :
    Runs machine (load entries i k) h out t ↔
      ∃ b, findBody h id = some b ∧ Runs machine (body entries (.object i) b)
        (note h id (.object i)) out t := by
  rw [runs_iff,load_effect,SetterScripts.inherited found,← fire_effect,fire,effect,
      Flow.Linear.lookup,Option.bind_eq_bind,Assign.bind_some_iff]
  exact ⟨fun ⟨_,hit,run⟩ => ⟨_,hit,runs_iff.mpr run⟩,
    fun ⟨_,hit,run⟩ => ⟨_,hit,runs_iff.mp (.write run)⟩⟩

end JsProof.JSCert.Registered.ArraySetterVM
