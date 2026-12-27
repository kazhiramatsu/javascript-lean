import Test262DataViewDirectRun

/-! The interpreter and the statement relation agree on every
complete trace, including all intermediate construction outcomes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDirect
open Objects DataViews Construction
open DataViewBytes (World)

variable {h t u : World} {item : Statement} {event : Event} {p : Program} {trace : List Event}

theorem step_iff : step h item = some (event,t) ↔ Step h item event t := by
  constructor
  · intro ok
    cases item with
    | bind name declare init =>
      rw [step] at ok
      cases hit : bind h name declare init with
      | none => rw [hit] at ok;cases ok
      | some after => rw [hit] at ok;cases ok;exact .bindValue hit
    | view name declare request =>
      rw [step] at ok
      split at ok
      · rename_i allowed
        obtain ⟨args,found,done⟩ := Assign.bind_some_iff.mp ok
        cases outcome : args.execute request.construct with
        | mk result finalState =>
          rw [outcome] at done
          cases result with
          | error e => cases done
          | ok v =>
            cases done
            exact .constructed allowed found (constructs_iff.mp outcome)
      · cases ok
    | abrupt expected request =>
      rw [step] at ok
      obtain ⟨args,found,done⟩ := Assign.bind_some_iff.mp ok
      cases outcome : args.execute request.construct with
      | mk result finalState =>
        rw [outcome] at done
        cases result with
        | ok _ => cases done
        | error e =>
          dsimp only [guard] at done
          cases accepted : expected.accepts finalState e with
          | false => rw [accepted] at done;cases done
          | true =>
            rw [accepted] at done;cases done
            exact .caught found (constructs_iff.mp outcome) accepted
    | check what expected =>
      rw [step] at ok
      obtain ⟨x,got,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨y,want,done⟩ := Assign.bind_some_iff.mp rest
      dsimp only [guard] at done
      cases accepted : Properties.same x y with
      | false => rw [accepted] at done;cases done
      | true =>
        rw [accepted] at done;cases done
        cases (Properties.same_iff x y).mp accepted
        exact .same got want
  · intro done
    cases done with
    | bindValue found => rw [step,found];rfl
    | constructed allowed found run =>
      rw [step,ite_eq_left allowed,found]
      dsimp only [Bind.bind,Option.bind,Operands.execute]
      rw [constructs_iff.mpr run];rfl
    | caught found run accepted =>
      rw [step,found]
      dsimp only [Bind.bind,Option.bind,Operands.execute]
      rw [constructs_iff.mpr run]
      dsimp only
      rw [accepted];rfl
    | same got want =>
      rw [step,got]
      dsimp only [Bind.bind,Option.bind]
      rw [want]
      dsimp only [Bind.bind,Option.bind]
      rw [(Properties.same_iff _ _).mpr rfl];rfl

theorem run_iff : run h p = some (trace,t) ↔ Runs h p trace t := by
  constructor
  · induction p generalizing h trace with
    | nil => intro eq;cases eq;exact .nil
    | cons s ss ih =>
      intro eq
      rw [run] at eq
      obtain ⟨⟨observed,r⟩,first,rest⟩ := Assign.bind_some_iff.mp eq
      obtain ⟨⟨events,last⟩,suffix,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .cons (step_iff.mp first) (ih suffix)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih =>
      rw [run,step_iff.mpr first]
      dsimp only [Bind.bind,Option.bind]
      rw [ih];rfl

theorem Runs.unique {other : List Event} (one : Runs h p trace t)
    (two : Runs h p other u) : trace = other ∧ t = u := by
  cases Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))
  exact ⟨rfl,rfl⟩

theorem Runs.count (ok : Runs h p trace t) : trace.length = p.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.DataViewDirect
