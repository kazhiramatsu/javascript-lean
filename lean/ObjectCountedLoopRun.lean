import ObjectCountedLoop

/-!
A finite check for every iteration, together with an invariant for the
state threaded through the body, implies a normal terminating execution.
The captured bound in the test is exclusive. No body state is reset.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.CountedLoop
open Values (Number)
open TopLevel (Env globalWrite)
variable {S : Type} {body : Transition S} {test : Nat → Bool} {inv : S → Prop}
  {strict : Bool} {key : Key} {limit i count : Nat}

def checks (test : Nat → Bool) : Nat → Nat → Bool
  | _,0 => true
  | i,k+1 => test i && checks test (i+1) k

theorem checks_iff : checks test i count = true ↔
    ∀ j, i ≤ j → j < i+count → test j = true := by
  induction count generalizing i with
  | zero =>
    constructor
    · intro _ j le lt;exact False.elim (Nat.not_lt.mpr le lt)
    · intro _;rfl
  | succ n ih =>
    rw [checks,Bool.and_eq_true,ih,Nat.add_succ i n,← Nat.succ_add]
    constructor
    · rintro ⟨head,tail⟩ j le lt
      rcases Nat.eq_or_lt_of_le le with same | later
      · rw [← same];exact head
      · exact tail j later lt
    · intro all
      exact ⟨all _ (Nat.le_refl _) (Nat.le_add_right _ _),
        fun j start => all j (Nat.le_trans (Nat.le_succ i) start)⟩

def Closed (inv : S → Prop) (test : Nat → Bool) (body : Transition S) :=
  ∀ i s, i+1 ≤ 2^53 → test i = true → inv s → ∃ t, body i s t ∧ inv t

theorem loop (ok : Closed inv test body) (strict : Bool)
    (checked : checks test i count = true) (bound : i + count = limit) (small : limit ≤ 2^53)
    {env : Env} (missing : TopLevel.find key env.locals = none) {s : S} (ready : inv s) :
    ∃ out t, Runs strict key limit body i (globalWrite env key (value i)) s out t ∧
      Finished env key strict limit out ∧ inv t := by
  induction count generalizing i env s with
  | zero =>
    have eq : i = limit := bound
    subst i
    have endAt : compare limit limit = false := by
      rw [compare,Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl _)]
    exact ⟨_,_,.stop (TopLevel.read_script missing ..) endAt,
      ⟨TopLevel.read_script missing ..,Object.own_put ..,keeps ..⟩,ready⟩
  | succ n ih =>
    rw [checks,Bool.and_eq_true] at checked
    rw [Nat.add_succ,← Nat.succ_add] at bound
    have lt : i < limit := bound ▸ Nat.le_add_right (i+1) n
    have fit := Nat.le_trans (Nat.succ_le_of_lt lt) small
    have cmp : compare i limit = true := by
      rw [compare,Number.natural_lt (Nat.le_trans (Nat.le_succ i) fit) small,decide_eq_true lt]
    obtain ⟨u,execute,next⟩ := ok i s fit checked.1 ready
    let before := globalWrite env key (value i)
    obtain ⟨out,t,steps,finish,good⟩ := ih checked.2 bound (env:=before) missing next
    exact ⟨_,_,.more (TopLevel.read_script missing ..) cmp execute (exact_increment fit)
      (TopLevel.assign_script missing ..) steps,finish.before (keeps ..),good⟩

theorem counted (ok : Closed inv test body) (strict : Bool)
    (checked : checks test i (limit-i) = true) (bounds : i ≤ limit) (small : limit ≤ 2^53)
    {env : Env} (missing : TopLevel.find key env.locals = none)
    (fresh : env.target.own key = none) (writable : env.target.extensible = true)
    {s : S} (ready : inv s) :
    ∃ beginEnv out t, Declared env key strict i beginEnv ∧
      Runs strict key limit body i beginEnv s out t ∧ Finished env key strict limit out ∧ inv t := by
  obtain ⟨out,t,steps,finish,good⟩ := loop ok strict checked (Nat.add_sub_of_le bounds)
    small (env:=globalWrite env key .undef) missing ready
  exact ⟨_,out,t,declared missing fresh writable strict i,steps,finish.before (keeps ..),good⟩

end JsProof.Objects.CountedLoop
