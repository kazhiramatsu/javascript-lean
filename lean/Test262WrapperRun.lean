import Test262WrapperExecution

/-! Proof of every command, including the final state after caught
exceptions. The ordinary profile works for all host date policies. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers
open Objects

def execute (family : Family) : List Command → World → Option (World × Bool)
  | [],h => some (h,false)
  | cmd :: rest,h => do
    let (u,first) ← step family h cmd
    let (t,later) ← execute family rest u
    return (t,first || later)

inductive Executes (host : Host) (family : Family) : List Command → World → World → Prop where
  | nil : Executes host family [] h h
  | cons : Step host family h cmd u → Executes host family rest u t →
      Executes host family (cmd :: rest) h t

theorem execute_sound (ok : execute family commands h = some (t,used))
    (allows : HostAgreement used host) : Executes host family commands h t := by
  induction commands generalizing h used with
  | nil => cases ok;exact .nil
  | cons cmd rest ih =>
    rw [execute] at ok
    obtain ⟨⟨u,first⟩,one,after⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,later⟩,many,result⟩ := Assign.bind_some_iff.mp after
    cases result
    refine .cons (step_correct one ?_) (ih many ?_)
    · exact fun yes => allows (by rw [yes];rfl)
    · exact fun yes => allows (by rw [yes,Bool.or_true])

def Command.probes : Command → Bool
  | .test .. => true
  | _ => false

def check (legacy : Bool) (p : Program) :=
  match execute p.family p.body initial with
  | none => false
  | some (_,used) => decide (used = legacy) && p.body.any Command.probes

structure Verified (legacy : Bool) (p : Program) : Prop where
  probes : p.body.any Command.probes = true
  replay : ∃ t, execute p.family p.body initial = some (t,legacy) ∧
    ∀ host, HostAgreement legacy host → Executes host p.family p.body initial t

theorem verified (ok : check legacy p = true) : Verified legacy p := by
  rw [check] at ok
  cases hit : execute p.family p.body initial with
  | none => rw [hit] at ok;cases ok
  | some out =>
    obtain ⟨t,used⟩ := out
    rw [hit,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1] at hit
    exact ⟨ok.2,t,hit,fun _ => execute_sound hit⟩

theorem disjoint (plain : check false p = true) : check true p = false := by
  obtain ⟨_,hit,_⟩ := (verified plain).replay
  rw [check,hit];rfl

theorem independent_execution (ok : Verified false p) :
    ∃ t, ∀ host, Executes host p.family p.body initial t := by
  obtain ⟨t,_,run⟩ := ok.replay
  exact ⟨t,fun host => run host (independent host)⟩

end JsProof.Test262.Wrappers
