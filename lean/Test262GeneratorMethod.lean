import Test262GeneratorMethodParse
import Test262GeneratorMethodDriver

/-!
All requested Script modes must parse the full source and have a
successful reduction trace. A declaration or an unresumed generator
alone cannot pass this profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

def Event.request : Event → Bool
  | .next .. => true
  | _ => false

def Report.observed (r : Report) : Bool :=
  r.events.any Event.request && r.events.any (fun e => !e.request)

def Program.run (strict : Bool) (p : Program) : Option Report := do
  guard (p.modeOK strict)
  let report ← execute {strict} p.commands
  guard report.observed
  return report

def Success (strict : Bool) (p : Program) : Prop :=
  p.modeOK strict = true ∧ ∃ r, Ran {strict} p.commands r ∧ r.observed = true

theorem run_sound {strict p r} (ok : Program.run strict p = some r) :
    p.modeOK strict = true ∧ Ran {strict} p.commands r ∧ r.observed = true := by
  rw [Program.run] at ok
  obtain ⟨_,mode,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,ran,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,tested,ok⟩ := Defaults.splitBind ok
  cases ok
  exact ⟨allowed mode,execute_sound ran,allowed tested⟩

def check (required : Modes) (p : Program) : Bool :=
  p.valid && (!required.includes false || (p.run false).isSome) &&
    (!required.includes true || (p.run true).isSome)

theorem selected {p required} (ok : check required p = true) (strict : Bool)
    (included : required.includes strict = true) :
    p.valid = true ∧ (p.run strict).isSome = true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨ok.1.1,?_⟩
  cases strict with
  | false =>
    have yes := ok.1.2
    rw [included] at yes
    exact yes
  | true =>
    have yes := ok.2
    rw [included] at yes
    exact yes

theorem success {p required} (ok : check required p = true) (strict : Bool)
    (included : required.includes strict = true) : Success strict p := by
  have yes := (selected ok strict included).2
  cases ran : p.run strict with
  | none => rw [ran] at yes; cases yes
  | some r =>
    obtain ⟨mode,rest⟩ := run_sound ran
    exact ⟨mode,r,rest⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ Success strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {required : Modes}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check required p = true) (strict : Bool) (included : required.includes strict = true) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,parsed read,success ok strict included⟩
end JsProof.Test262.GeneratorMethod
