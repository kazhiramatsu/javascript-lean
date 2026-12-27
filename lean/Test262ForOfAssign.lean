import Test262ForOfAssignSetter

/-!
The source claim includes the materialized property operation and
execution of the for-of state machine. The explicit setter call occurs
before cleanup and its exception is not replaced by a close error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Target
def check : Program → Bool
  | .assigned lhs x want count =>
    match success lhs x count.isSome with
    | some output => decide
        (output.state.result = some (.primitive want.datum) ∧
        output.state.visits = count.getD 1)
    | none => false
  | .setter nested x visits returns =>
    match failure nested x with
    | some output =>
      decide (output.exit = exception ∧ output.state.visits = visits ∧
        output.state.returns = returns)
    | none => false

def Observed : Program → Prop
  | .assigned lhs x want count =>
    assign lhs (.primitive x.datum) = some (.primitive want.datum) ∧
    Execution (single lhs x count.isSome) [] 2 .undef {} (complete x count.isSome) ∧
    count.getD 1 = 1
  | .setter nested x visits returns =>
    let before := prepare nested (({} : State).emit .outerNext)
    let value := Objects.Value.primitive x.datum
    (nested = true → ∃ o, Objects.Arrays.literal (some 1) [some value] = some o ∧
      Objects.Arrays.lengthOf o = some (1,true) ∧
      o.own (Objects.Assign.indexKey 0) = some (.fresh value)) ∧
    Objects.Set calls (world accessor before) 0 (key "attr") value receiver 2
      (.throwValue reason,world accessor (failed x before)) ∧
    Execution (engine nested x .primitive) [] 1 .undef {} (answer nested x {}) ∧
    visits = 0 ∧ returns = 1

theorem check_iff {p} : check p = true ↔ Observed p := by
  cases p with
  | assigned lhs x want count =>
    rw [check,success_exact]
    change decide ((some (Objects.Value.primitive x.datum)) = some (.primitive want.datum) ∧
      1 = count.getD 1) = true ↔ _
    rw [decide_eq_true_iff,Observed,assigned]
    constructor
    · rintro ⟨eq,n⟩; exact ⟨eq,single_exact ..,n.symm⟩
    · rintro ⟨eq,_,n⟩; exact ⟨eq,n.symm⟩
  | setter nested x visits returns =>
    rw [check,failure_exact]
    change decide (exception = exception ∧ 0 = visits ∧ 1 = returns) = true ↔ _
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨_,n,k⟩
      exact ⟨fun _ => singleton _,setter_effect ..,close_order ..,n.symm,k.symm⟩
    · rintro ⟨_,_,_,n,k⟩; exact ⟨rfl,n.symm,k.symm⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lex strict source ts ∧ read ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ read ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,observed⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr observed⟩

end JsProof.Test262.ForOf.Target
