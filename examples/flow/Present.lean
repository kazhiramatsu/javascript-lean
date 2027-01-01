import FlowInput

namespace UserProof
open JsProof.Flow
abbrev m := FlowInput.program

def present : Contract where
  name := "present"
  pre := fun _ _ _ => True
  post := fun before _ args out after =>
    after = before ∧ out = .ok (flag (!nullish (args.headD .undef)))

def contracts := [present]

/-- No user conversion is admissible here, even when the caller
supplies an object with a throwing conversion method or a revoked proxy. -/
theorem pure_comparison (x : Val) :
    primitiveBinary (.loose true) x (.primitive .null) = some (.ok (flag (!nullish x))) := by
  cases x with
  | primitive d => cases d <;> rfl
  | _ => rfl

theorem checked : Verified m contracts := by
  refine ⟨(by intro bad; cases bad),(by decide +kernel),.cons ⟨rfl,?_,?_⟩ .nil⟩
  · exact Contract.witness (args := []) (by intro _ mem; cases mem) trivial
  · intro h r args _
    let s : World := ⟨h,[Env.params ["x"] args],r⟩
    have found : Module.lookup m s "x" = some (args.headD .undef) := by
      cases args <;> rfl
    refine ⟨_,s,Runs.returned (Runs.binary (Runs.localValue found) rfl ?_
      (pure_comparison (args.headD .undef))),rfl,rfl⟩
    exact .done

end UserProof
