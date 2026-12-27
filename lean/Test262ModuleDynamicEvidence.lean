import Test262ModuleDynamicLoad

/-!
Every recognized rejection has an independent cause in the supplied
program and its host. In particular, a malformed or missing piece of a
static graph cannot stand in for a failed ResolveExport obligation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic
open Values

open Objects
open ModuleTree (allowed)

theorem evaluated {host db path cause} (valid : host.valid path = true)
    (seen : Modules.table host.files = some db)
    (ok : throwsBuiltin host db path = some cause) : Rejects host (.string path) cause := by
  unfold throwsBuiltin at ok
  obtain ⟨m,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨e,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨run,imp,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,eq,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  obtain ⟨link,ops,leaf,steps⟩ := Modules.imported imp
  exact .evaluation valid seen link leaf steps (of_decide_eq_true (allowed eq))

theorem requested {host path cause} (ok : dependency host path = some cause) :
    Rejects host (.string path) cause := by
  unfold dependency at ok
  obtain ⟨_,check,ok⟩ := Assign.bind_some_iff.mp ok
  have valid := allowed check
  cases missing : host.absent with
  | some name =>
    rw [missing] at ok
    obtain ⟨_,good,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨empty,same⟩ := Bool.and_eq_true_iff.mp (allowed good)
    cases ok
    exact .unavailable valid (missing.trans (congrArg some (of_decide_eq_true same))) (List.isEmpty_iff.mp empty)
  | none =>
    rw [missing] at ok
    change (if collision path host.files then some .syntax else _) = some cause at ok
    split at ok
    next bad =>
      obtain ⟨f,files,eq,invalid⟩ := collision_reason bad
      cases ok
      exact .syntax valid files eq invalid
    next =>
      obtain ⟨db,seen,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨status,linked,ok⟩ := Assign.bind_some_iff.mp ok
      split at ok
      next fail =>
        cases ok
        exact .linking valid seen (Modules.link_sound linked) fail
      next => exact evaluated valid seen ok

theorem rejected {host arg cause} (ok : rejection host arg = some cause) :
    Rejects host arg cause := by
  cases arg with
  | string _ => exact requested ok
  | object _ =>
    rw [rejection] at ok
    by_cases yes : (host.absent.isNone && host.files.isEmpty) = true
    · rw [ite_eq_left yes] at ok
      cases ok
      exact .conversion
    · rw [ite_eq_right yes] at ok
      contradiction

end JsProof.Test262.ModuleDynamic
