import FlowClassRegExpDirectionCall

/-! The complete call also agrees with the executable checker,
    including the exact output heap on success. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectional.DirectionFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence fetch expectTrue Confirms machine)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire)
open RegExpDirections (Rule)
open RegExpTemplate (text)

open RegExpMatch.AccessFlow (checked)
open StringPattern.PatternFlow (lookup_exact)

theorem exact_exec {x p s h v t} :
    direct x p s h = some (v,t) ↔ Direct x p s h v t := by
  refine ⟨direct_ok,?_⟩
  rintro ⟨read,z,u,r,converted,ran,rfl⟩
  rw [direct,checked.mpr read]
  dsimp only [Option.bind_eq_bind,guard,Option.bind_some]
  have src : Strings.toText (native x).strings h (text s) = some (.normal z,u) :=
    Strings.coerce_iff.mpr converted
  rw [src]
  dsimp only [Option.bind_some]
  rw [RegExpDirections.run_iff.mpr ran]
  rfl

theorem exact_send {p s m h v t} :
    call p s h m = some (v,t) ↔ Called p s h m v t := by
  refine ⟨called,?_⟩
  intro ok
  cases ok with
  | exec made ran =>
    dsimp only [call]
    rw [made.1]
    exact exact_exec.mpr ran
  | matching read made ran =>
    rename_i u x w
    have chosen := lookup_exact.mpr read
    have selected : lookup s h = some u := by
      rw [lookup]
      dsimp only
      rw [chosen,Option.bind_eq_bind,Option.bind_some]
      rfl
    rw [call,selected]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [made.1]
    dsimp only [invoke]
    rw [Strings.Protocol.run_iff.mpr ran.string]
    rfl

end JsProof.Test262.RegExpDirectional.DirectionFlow
