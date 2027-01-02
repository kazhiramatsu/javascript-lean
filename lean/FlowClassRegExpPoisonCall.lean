import FlowClassRegExpPoisonPort

/-! Observe any thrown object's constructor in the actual post-call heap. Keep
    native syntax and type errors separate from a user-thrown harness error. -/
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

def accept : Goal → Exit → Plan Unit
  | .typeError,.typeError | .syntaxError,.syntaxError => .done ()
  | .harness,.raised (.object i) => RegExpRecompile.ChangeFlow.read (constructor i)
  | _,_ => .blocked "unexpected recompile completion"

theorem accept_iff {g c} :
    Runs machine (accept g c) m () t ↔ Caught m g c ∧ t = m := by
  constructor
  · intro ran
    cases g <;> cases c <;> try cases ran
    · exact ⟨.typeError,rfl⟩
    · exact ⟨.syntaxError,rfl⟩
    rename_i v
    cases v with
    | object =>
      obtain ⟨seen,rfl⟩ := read_iff.mp ran
      exact ⟨.harness seen,rfl⟩
    | _ => cases ran
  rintro ⟨seen,rfl⟩
  cases seen with
  | typeError | syntaxError => exact .done
  | harness hit => exact read_iff.mpr ⟨hit,rfl⟩

theorem caught_iff {g c} : caught m g c = true ↔ Caught m g c := by
  refine ⟨observed,?_⟩
  intro h
  cases h with
  | typeError | syntaxError => rfl
  | harness hit => exact checked.mpr hit

theorem catch_again (eq : Same m n) {g c} (hit : Caught m g c) : Caught n g c := by
  cases hit with
  | typeError => exact .typeError
  | syntaxError => exact .syntaxError
  | harness hit => rw [eq.heap] at hit;exact .harness hit

def callPlan (i : ObjectId) (p f : V) (g : Goal) : Plan Unit :=
  (Flow.Recompile.invoke port runtime (.object i) p f).bind (accept g)

theorem called_iff {i p f g} : Runs machine (callPlan i p f g) m () t ↔ Called m i p f g t := by
  rw [callPlan,Runs.bind_iff]
  constructor
  · rintro ⟨c,_,ran,last⟩
    obtain ⟨hit,rfl⟩ := accept_iff.mp last
    exact ⟨c,(Flow.Recompile.invoke_iff models).mp ran,hit⟩
  rintro ⟨c,ran,last⟩
  exact ⟨c,_,(Flow.Recompile.invoke_iff models).mpr ran,accept_iff.mpr ⟨last,rfl⟩⟩

theorem call_iff {i p f g} :
    Runs machine (callPlan i p f g) m () t ↔ call m i p f g = some t := by
  rw [called_iff]
  refine ⟨?_,called⟩
  rintro ⟨_,ran,hit⟩
  rw [call,Objects.RegExpRecompile.compiled_iff.mpr ran]
  exact ite_eq_left (caught_iff.mpr hit)

theorem call_again (eq : Same m n) {i p f g} (hit : Called m i p f g t) :
    ∃ u, Runs machine (callPlan i p f g) n () u ∧ Same t u := by
  obtain ⟨_,ran,last⟩ := hit
  obtain ⟨u,next,kept⟩ := eq.compiled respects ran
  exact ⟨u,called_iff.mpr ⟨_,next,catch_again kept last⟩,kept⟩

end JsProof.Test262.RegExpCompileCoercion.PoisonFlow
