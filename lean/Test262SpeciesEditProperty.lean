import Test262SpeciesEditPropertyCall

/-! Successful method execution produces a result before verifyProperty
runs. Its final heap includes the helper's observable writes and deletion.
Every source, including the expected descriptor, is checked as a whole. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEditProperties
open Objects
open SpeciesProperties (project verification Verified verify_iff)

def Returns (prog : Program) (t : Realm) : Prop :=
  ∃ plan h id u, prog.prepare = some (plan,h) ∧ Applied plan h (.normal (.object id),u) ∧
    SpeciesScripts.bind true u prog.result (.object id) = some t

theorem result_iff {prog : Program} {t : Realm} : result prog = some t ↔ Returns prog t := by
  constructor
  · intro ok
    obtain ⟨⟨plan,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    cases tag with
    | normal v =>
      cases v with
      | object id => exact ⟨_,_,_,_,ready,run_iff.mp ran,rest⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨plan,h,id,u,ready,ran,bound⟩
    exact Assign.bind_some_iff.mpr ⟨_,ready,Assign.bind_some_iff.mpr ⟨_,run_iff.mpr ran,bound⟩⟩

theorem Returns.unique {prog : Program} {t u : Realm}
    (a : Returns prog t) (b : Returns prog u) : t = u :=
  Option.some.inj ((result_iff.mpr a).symm.trans (result_iff.mpr b))

theorem Returns.independent {prog : Program} {t : Realm} (a : Returns prog t) (expected : Property) :
    Returns {prog with expected := expected} t :=
  result_iff.mp ((independent_result prog expected).trans (result_iff.mpr a))

def Runs (prog : Program) (t : Store) : Prop :=
  ∃ h, Returns prog h ∧ Verified h prog.result prog.expected t

theorem run_complete_iff {prog : Program} {t : Store} : run prog = some t ↔ Runs prog t := by
  rw [run,Assign.bind_some_iff]
  constructor
  · rintro ⟨h,ran,seen⟩
    exact ⟨h,result_iff.mp ran,verify_iff.mp seen⟩
  · rintro ⟨h,ran,seen⟩
    exact ⟨h,result_iff.mpr ran,verify_iff.mpr seen⟩

theorem Runs.unique {prog : Program} {t u : Store} (a : Runs prog t) (b : Runs prog u) : t = u :=
  Option.some.inj ((run_complete_iff.mpr a).symm.trans (run_complete_iff.mpr b))

def Completes (prog : Program) : Prop := valid prog = true ∧ ∃ t, Runs prog t

theorem check_iff {prog : Program} : check prog = true ↔ Completes prog := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨closed,ok⟩
    cases seen : run prog with
    | none => rw [seen] at ok;cases ok
    | some t => exact ⟨closed,t,run_complete_iff.mp seen⟩
  · rintro ⟨closed,_,ok⟩
    rw [run_complete_iff.mpr ok]
    exact ⟨closed,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts prog h t, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some prog ∧ valid prog = true ∧ Returns prog h ∧
    DescriptorScripts.Acts strict true (project h) (verification prog.result prog.expected) t

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens} {prog : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some prog)
    (ok : check prog = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨closed,t,h,ran,verified⟩ := check_iff.mp ok
  exact ⟨a,b,ts,prog,h,t,lexedWith _ bind comment tokens strict,parsed,closed,ran,
    DescriptorScripts.step_iff.mp (verified.both_modes strict)⟩

end JsProof.Test262.SpeciesEditProperties
