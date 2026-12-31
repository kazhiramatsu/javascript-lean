import Test262RegExpCaseRenderingAssign

/-! Both policies are run on the very same heap. The localised path
requires agreement with Unicode casing at the actual input only. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpCaseRendering
open Objects
open Values (Text)
open StringScripts (World State getter)
open Strings
open Strings.Casing (Direction)
open RegExpDisplay (Render Original)
open RegExpRecompile (Machine)
open RegExpReplacementRendering (compact grouped Admits admits attested)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)
open RegExpStringCoercion (library Read converted)

def answer (k : Target) (r : Render) (m : Machine) (i : ObjectId) : Option Text := do
  let x ← RegExpStringCoercion.read r m i
  let y := Casing.transform k.direction x
  if Casing.check k.direction x y then return y
  none

def CallsCase (k : Target) (r : Render) (m : Machine) (i : ObjectId) (x y : Text) :=
  if k.locale then
    ∀ host : LocaleCase.Host, host.defaultLocale = "en-US" →
      host.transformCase k.direction x = Casing.transform k.direction x →
      LocaleCase.execute host k.direction (library r m) m.heap (.object i) = some (.ok y,m.heap)
  else
    Casing.run k.direction (library r m) m.heap (.object i) = some (.ok y,m.heap)

def Returned (k : Target) (r : Render) (m : Machine) (i : ObjectId) (y : Text) :=
  ∃ x, Read r m i x ∧ Casing.Direct k.direction x y ∧ CallsCase k r m i x y

theorem returned (ok : answer k r m i = some y) : Returned k r m i y := by
  obtain ⟨x,hit,rest⟩ := bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next good =>
    cases rest
    have cast := converted hit
    have direct := Casing.check_iff.mp good
    refine ⟨x,cast,direct,?_⟩
    unfold CallsCase
    split
    · intro host english agrees
      let domain : LocaleCase.Domain := fun d z => decide (z = x ∧ d = k.direction)
      have enabled : LocaleCase.Agrees host domain := by
        refine ⟨english,?_⟩
        intro d z inside
        obtain ⟨rfl,rfl⟩ := of_decide_eq_true inside
        exact agrees
      exact LocaleCase.Normal.runs (domain := domain) ⟨rfl,x,cast.coerce,direct.1,
        decide_eq_true ⟨rfl,rfl⟩,direct.2⟩ enabled
    · exact Casing.normal_iff.mpr ⟨rfl,x,cast.coerce,direct⟩
  next => cases rest

theorem input {k : Target} {s y : Text} (state : Prepared k s i m)
    (result : Returned k r m i y) :
    Casing.Direct k.direction (RegExpQuotation.wrap (r ⟨s,[]⟩) []) y := by
  obtain ⟨_,code,_⟩ := state.2
  obtain ⟨x,cast,done,_⟩ := result
  obtain ⟨p,hit,_,_,eq,_⟩ := cast.shown
  rw [code] at hit
  cases hit
  rw [eq] at done
  exact done

end JsProof.Test262.RegExpCaseRendering
