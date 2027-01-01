import FlowInput

set_option backward.match.sparseCases false
namespace UserProof
open JsProof.Flow JsProof.Test262.NumberOps
abbrev m := FlowInput.program

/-- A mathematical integer exactly represented by the Number argument. -/
def Fits (x : Val) (z : Int) : Prop :=
  ∃ n : JsProof.Values.Number, x = number n ∧ Exact (.number n) z ∧ z.natAbs ≤ 2^53 - 1

def exact : Contract where
  name := "exact"
  pre := fun _ _ _ => True
  post := fun h _ args out t =>
    t = h ∧ ((∃ z, Fits (args.headD .undef) z ∧ out = .ok (big z)) ∨
      ((¬ ∃ z, Fits (args.headD .undef) z) ∧ out = .ok (.primitive .null)))

def contracts := [exact]

def accepts : Val → Bool
  | .primitive (.number n) => isSafeInteger (.number n)
  | _ => false

theorem decide_arg (x : Val) :
    ConversionCall.observe isSafeInteger x =
      flag (accepts x) := by
  cases x with
  | primitive d => cases d <;> rfl
  | _ => rfl

theorem accepts_iff (x : Val) : accepts x = true ↔ ∃ z, Fits x z := by
  constructor
  · intro h
    cases x with
    | primitive d =>
      cases d with
      | number n =>
        obtain ⟨z,eq,le⟩ := (isSafeInteger_iff _).mp h
        exact ⟨z,n,rfl,eq,le⟩
      | _ => cases h
    | _ => cases h
  · rintro ⟨z,n,rfl,eq,le⟩
    exact (isSafeInteger_iff _).mpr ⟨z,eq,le⟩

def condExpr : Expr := .conversionCall .safe [.ident "x"]
def castExpr : Expr := .conversionCall .bigint [.ident "x"]

theorem checked : Verified m contracts := by
  refine ⟨(by intro bad; cases bad),(by decide +kernel),.cons ⟨rfl,?_,?_⟩ .nil⟩
  · exact Contract.witness (args := []) (by intro _ mem; cases mem) trivial
  · intro h r args _
    let s : World := ⟨h,[Env.params ["x"] args],r⟩
    let x := args.headD .undef
    have found : Module.lookup m s "x" = some x := by cases args <;> rfl
    have cond : Runs (guarded m contracts) (eval m condExpr) s (.ok (flag (accepts x))) s := by
      apply ConversionCall.single _ (Runs.localValue found)
      · change Runs _ (Act.pure (ConversionCall.observe isSafeInteger x)) _ _ _
        rw [decide_arg]
        exact .done
      · cases args <;> rfl
    cases ok : accepts x with
    | true =>
      rw [ok] at cond
      obtain ⟨z,n,eq,mag,le⟩ := (accepts_iff x).mp ok
      have result : Runs (guarded m contracts) (eval m castExpr) s (.ok (big z)) s := by
        refine ConversionCall.single ?_ (Runs.localValue found) ?_
        · cases args <;> rfl
        · rw [eq]
          exact (ConversionCall.number_bigint n z).mpr ⟨mag,rfl⟩
      have ran : Runs (guarded m contracts)
          (exec m (.branch condExpr (.ret castExpr) .skip)) s (.error (.ret (big z))) s := by
        apply Runs.branch cond
        change Runs _ (exec m (.ret castExpr)) _ _ _
        rw [exec]
        exact result.thenDo .done
      refine ⟨.ok (big z),s,?_,rfl,.inl ⟨z,⟨n,eq,mag,le⟩,rfl⟩⟩
      have body : Runs (guarded m contracts) (execList m
          [.branch condExpr (.ret castExpr) .skip,.ret (.lit (.primitive .null))])
          s (.error (.ret (big z))) s := by
        rw [execList,Act.bind]
        exact ran.bind .done
      unfold Act.finishCall
      exact body.bind .done
    | false =>
      rw [ok] at cond
      apply wp.statement (t := s) (Runs.branch cond .done)
      refine ⟨_,s,Runs.returned .done,rfl,.inr ⟨?_,rfl⟩⟩
      intro fits
      have yes := (accepts_iff x).mpr fits
      rw [ok] at yes
      cases yes

end UserProof
