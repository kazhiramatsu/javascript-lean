import Test262SpeciesCaptureLog

/-! The accepted trace includes a single constructor invocation.
The observed arguments count is its unique actual argument. The two
observable properties of a full frame coincide in both Script modes. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesCaptures
open Objects

def run (p : Program) : Option (Realm × Nat × ObjectId) := do
  let h ← invoke p
  let n ← observe p h
  let receiverId ← inspectCall p h n
  return (h,n,receiverId)

structure Runs (p : Program) (h : Realm) (n receiverId : Nat) : Prop where
  called : Returns p h
  after : Observed p h n
  log : Recorded p h n receiverId

variable {p : Program} {h : Realm} {n receiverId : Nat}

theorem run_complete_iff : run p = some (h,n,receiverId) ↔ Runs p h n receiverId := by
  constructor
  · intro ok
    obtain ⟨t,ran,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨size,seen,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨receiver,recorded,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨invoke_iff.mp ran,observe_iff.mp seen,recorded_iff.mp recorded⟩
  · intro ok
    refine Assign.bind_some_iff.mpr ⟨_,invoke_iff.mpr ok.called,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,observe_iff.mpr ok.after,?_⟩
    exact Assign.bind_some_iff.mpr ⟨_,recorded_iff.mpr ok.log,rfl⟩

theorem Runs.unique {t : Realm} {m other : Nat} (left : Runs p h n receiverId) (right : Runs p t m other) :
    (h,n,receiverId) = (t,m,other) :=
  Option.some.inj ((run_complete_iff.mpr left).symm.trans (run_complete_iff.mpr right))

theorem Runs.arity (ok : Runs p h n receiverId) :
    p.claims.length.eval = some (.number (.ofNat 1)) := by
  obtain ⟨d,val,equal⟩ := ok.after.arity
  cases equal
  exact val

theorem Runs.count (ok : Runs p h n receiverId) :
    p.claims.first.eval = some (.number (.ofNat n)) ∧ n ≤ Arrays.maxLength := by
  obtain ⟨d,val,equal⟩ := ok.after.size
  obtain ⟨_,_,_,_,_,small⟩ := ok.after.arguments
  cases equal
  exact ⟨val,small⟩

theorem Runs.integer_count (ok : Runs p h n receiverId) {k : Nat} (small : k ≤ ArraySearch.limit)
    (expected : p.claims.first.eval = some (.number (.ofNat k))) : n = k := by
  have eq := Option.some.inj (ok.count.1.symm.trans expected)
  exact count_injective (Nat.le_trans ok.count.2 (by decide)) small
    (congrArg Objects.Value.primitive eq)

theorem Runs.positive_zero (ok : Runs p h n receiverId)
    (expected : p.claims.first.eval = some (.number .posZero)) :
    n = 0 ∧ ∃ fn, SpeciesScripts.objectNamed h p.fn = some fn ∧
      history h fn = [(.object receiverId,[.primitive (.number .posZero)])] := by
  obtain ⟨id,_,_,found,_,log,_⟩ := ok.log
  have zero : n = 0 := ok.integer_count (by decide) expected
  rw [zero] at log
  exact ⟨zero,id,found,log⟩

def check (p : Program) : Bool := valid p && (run p).isSome
def Completes (p : Program) : Prop := valid p = true ∧ ∃ h n receiverId, Runs p h n receiverId

theorem check_iff : check p = true ↔ Completes p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨closed,seen⟩
    cases done : run p with
    | none => rw [done] at seen;cases seen
    | some state =>
      obtain ⟨t,size,id⟩ := state
      exact ⟨closed,t,size,id,run_complete_iff.mp done⟩
  · rintro ⟨closed,_,_,_,ok⟩
    rw [run_complete_iff.mpr ok]
    exact ⟨closed,rfl⟩

theorem reject_negative_zero (expected : p.claims.first.eval = some (.number .negZero)) :
    check p = false := by
  cases seen : check p with
  | false => rfl
  | true =>
    obtain ⟨_,_,count,_,ok⟩ := check_iff.mp seen
    have mismatch := congrArg Objects.Value.primitive (Option.some.inj (ok.count.1.symm.trans expected))
    exact False.elim (not_negative_zero count mismatch)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p h n receiverId, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ valid p = true ∧ Runs p h n receiverId ∧
    (∀ f iter, Captures (ArgumentScripts.withMethods strict (slots n) f iter) n) ∧
    (if strict then [] else ArgumentScripts.aliases 0 [] [SpeciesScripts.index n]) = []

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨closed,h,n,receiverId,ran⟩ := check_iff.mp ok
  exact ⟨a,b,ts,p,h,n,receiverId,lexedWith _ bind comment tokens strict,parsed,closed,ran,
    fun f iter => (both_modes n strict f iter).1,(both_modes n strict 0 0).2⟩

end JsProof.Test262.SpeciesCaptures
