import FlowClassRegExpPoisonValue

/-! A literal receiver allocates before evaluation of the arguments. A bound
    receiver reads the current subject property without an allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileCoercion.PoisonFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires Code)
open StringScripts (operations State)
open RegExpIterator (globalId)
open RegExpSetSite (Literal)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session read_iff
  build build_iff build_again heap_again)
open RegExpCompileAlias.AliasFlow (reserves reserves_iff declared_iff place place_iff placed_iff)
open RegExpCompileGuard.GuardFlow (symbolPlan symbol_iff symbol_checked)
open RegExpCursor.CursorFlow (literalFields record_effect)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}

def receiverPlan (s : Setup) (k : Sites) : Option Literal → Plan ObjectId
  | some x => build false x
  | none => (RegExpRecompile.ChangeFlow.read (RegExpBirth.lookup s.subject k.subject)).bind
      fun _ => .done k.subject

theorem receiver_iff {s k x i} :
    Runs machine (receiverPlan s k x) m i t ↔ receiver s k m x = some (i,t) := by
  cases x with
  | some => exact build_iff
  | none =>
    rw [receiverPlan,Runs.bind_iff,receiver]
    constructor
    · rintro ⟨_,_,first,last⟩
      cases last
      obtain ⟨hit,rfl⟩ := read_iff.mp first
      exact ite_eq_left (checked.mpr hit)
    intro ok
    split at ok
    next hit =>
      cases ok;exact ⟨_,_,read_iff.mpr ⟨checked.mp hit,rfl⟩,.done⟩
    next => cases ok

theorem receiver_again (eq : Same m n) {s k x i} (hit : Receiver s k m x i t) :
    ∃ u, Runs machine (receiverPlan s k x) n i u ∧ Same t u := by
  cases hit with
  | literal entry => exact build_again eq entry
  | bound seen =>
    rw [eq.heap] at seen
    exact ⟨_,.bind (read_iff.mpr ⟨seen,rfl⟩) .done,eq⟩

end JsProof.Test262.RegExpCompileCoercion.PoisonFlow
