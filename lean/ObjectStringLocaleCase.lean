import ObjectStringCaseLaws

/-! ECMA-402 (2025) §20.1.1–2.1 for no explicit locale argument.
Implementation-derived transformation is a parameter. It is compared
to the reference only on a declared input domain, after ToString. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Objects.Strings.LocaleCase
open Casing (Direction transform Transformed)
open Values (Text)

abbrev Domain := Direction → Text → Bool

structure Host where
  defaultLocale : String
  transformCase : Direction → Text → Text

structure Agrees (engine : Host) (domain : Domain) : Prop where
  locale : engine.defaultLocale = "en-US"
  rows : ∀ d s, domain d s = true → engine.transformCase d s = transform d s

def reference : Host := ⟨"en-US",transform⟩

theorem reference_agrees (domain : Domain) : Agrees reference domain :=
  ⟨rfl,fun _ _ _ => rfl⟩

variable {S : Type} {ops : Ops S} {h t : Heap S} {v : Value} {d : Direction}
  {s w : Text} {domain : Domain} {engine : Host}

def hostStep (engine : Host) (d : Direction) : Entrance.Continue S Text := fun s _ h =>
  let out := engine.transformCase d s
  if out.length ≤ 9007199254740991 then some (.ok out,h) else none

def execute (engine : Host) (d : Direction) (ops : Ops S) (h : Heap S) (v : Value) :=
  Entrance.execute ops h v none (hostStep engine d)

def finish (domain : Domain) (d : Direction) : Entrance.Continue S Text := fun s arg h =>
  if domain d s then Casing.finish d s arg h else none

def run (domain : Domain) (d : Direction) (ops : Ops S) (h : Heap S) (v : Value) :=
  Entrance.execute ops h v none (finish domain d)

def Normal (domain : Domain) (d : Direction) (ops : Ops S) (h : Heap S)
    (v : Value) (w : Text) (t : Heap S) :=
  nullish v = false ∧ ∃ s, Coerced ops h v .string ops.codec.asText (.normal s,t) ∧
    Text.Representable s ∧ domain d s = true ∧ Transformed d s w ∧ Text.Representable w

theorem normal_iff : run domain d ops h v = some (.ok w,t) ↔ Normal domain d ops h v w t := by
  constructor
  · intro ok
    obtain ⟨⟨res,u⟩,start,done⟩ := Assign.bind_some_iff.mp ok
    cases Entrance.run_iff.mp start with
    | required | invalid | thrown => cases done
    | receiver yes cast form =>
      cases form with
      | plain =>
        dsimp only [finish] at done
        split at done
        next member =>
          dsimp only [Casing.finish] at done
          split at done
          next small =>
            cases done
            have valid := representable (coerce_iff.mpr cast)
            exact ⟨yes,_,cast,valid,member,Casing.transform_iff.mp rfl,
              (Casing.transform_iff.mp rfl).valid valid.1,small⟩
          next => cases done
        next => cases done
  · rintro ⟨yes,s,cast,_,member,mapped,_,bound⟩
    have start := Entrance.run_iff.mpr (.receiver yes cast .plain)
    rw [run,Entrance.execute,start]
    change finish domain d s none t = _
    rw [finish,ite_eq_left member,Casing.finish,Casing.transform_iff.mpr mapped]
    exact ite_eq_left bound

theorem Normal.runs (ok : Normal domain d ops h v w t) (host : Agrees engine domain) :
    execute engine d ops h v = some (.ok w,t) := by
  obtain ⟨yes,s,cast,_,member,mapped,_,bound⟩ := ok
  have start := Entrance.run_iff.mpr (.receiver yes cast .plain)
  rw [execute,Entrance.execute,start]
  change hostStep engine d s none t = _
  rw [hostStep,host.rows d s member,Casing.transform_iff.mpr mapped]
  exact ite_eq_left bound

theorem failure_iff :
    run domain d ops h v = some (.error error,t) ↔ Entrance.Stopped ops h v none error t := by
  constructor
  · intro ok
    obtain ⟨⟨res,u⟩,start,done⟩ := Assign.bind_some_iff.mp ok
    cases res with
    | stop => cases done;exact Entrance.stopped_iff.mpr (Entrance.run_iff.mp start)
    | ready =>
      dsimp only [finish] at done
      split at done
      · dsimp only [Casing.finish] at done; split at done <;> cases done
      · cases done
  · intro stopped
    exact stopped _ _

theorem failure (ok : run domain d ops h v = some (.error error,t)) (engine : Host) :
    execute engine d ops h v = some (.error error,t) :=
  (failure_iff.mp ok) _ _

theorem run_for_host (ok : run domain d ops h v = some (res,t)) (host : Agrees engine domain) :
    execute engine d ops h v = some (res,t) := by
  cases res with
  | error => exact failure ok engine
  | ok => exact (normal_iff.mp ok).runs host

end JsProof.Objects.Strings.LocaleCase
