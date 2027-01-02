import FlowClassRegExpRejectCall

/-! Every probe uses its own argument expression and the same
    mutable holder. Catch compares the kind of the actual completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchReject.RejectFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open RegExpMatch (literalId initial operations Construct)
open RegExpMatch.AccessFlow (path path_effect resolves assign_effect)
open SpeciesConstructor (ctorKey)
open StringScripts (World proto)
open StringScripts.StringFlow (V Code fire fires basic basic_effect allocate)
open StringMatchIterator (species)
variable {g : Gate} {p : Program} {x : Probe} {h t u : World} {v : V}

def row (p : Program) (x : Probe) : Code Unit :=
  (prepare p.gate x).bind fun v =>
    (attempt p v).bind fun
      | .typeError => expectTrue x.expectsTypeError
      | _ => .blocked "expected early TypeError"

theorem row_iff : Runs machine (row p x) h () t ↔ Checked p h x t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨_,w,built,rest⟩
    obtain ⟨seen,⟨_,val,set⟩,lookup⟩ := prepare_iff.mp built
    obtain ⟨out,_,hit,last⟩ := Runs.bind_iff.mp rest
    cases out with
    | normal | throwValue => cases last
    | typeError =>
      obtain ⟨expect,rfl⟩ := (Confirms.test ..).run.mp last
      exact ⟨seen,_,_,w,val,set,lookup,expect,any_constructor.mp hit⟩
  rintro ⟨seen,v,u,w,val,set,lookup,expect,all⟩
  exact ⟨v,w,prepare_iff.mpr ⟨seen,⟨u,val,set⟩,lookup⟩,
    .bind (any_constructor.mpr all) ((Confirms.test ..).run.mpr ⟨expect,rfl⟩)⟩

theorem early (lookup : RegExpMatch.Resolved h g.before) : Gate.prepare h g = true := by
  cases g with
  | borrowed | constructor => rfl
  | species => exact resolves.mpr lookup

theorem step_iff : Runs machine (row p x) h () t ↔ step p h x = some t := by
  rw [row_iff]
  refine ⟨?_,checked⟩
  rintro ⟨seen,v,u,w,val,set,lookup,expect,all⟩
  rw [step,ite_eq_left (early seen),val]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [put_iff.mp (placed.mpr set)]
  dsimp only [Option.bind_some]
  rw [ite_eq_left (resolves.mpr lookup),
    attempt_result.mp (any_constructor.mpr all)]
  dsimp only [Option.bind_some]
  rw [ite_eq_left expect]
  rfl

end JsProof.Test262.RegExpMatchReject.RejectFlow
