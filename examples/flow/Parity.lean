import FlowInput

open JsProof.Flow
namespace UserProof
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

abbrev m := FlowInput.program
def encode (n : Nat) := big n
def test (even : Bool) (n : Nat) :=
  flag (decide (n % 2 = if even then 0 else 1))
def name (even : Bool) := if even then "even" else "odd"
def spec (b : Bool) := single (name b) encode (fun _ => True) (fun n => .ok (test b n))
def contracts := [spec true,spec false]

def rank : Measure := fun _ _ _ args =>
  match firstArgument args with
  | .primitive (.big n) => n.toNat
  | _ => 0

def parameter := Expr.ident "n"
def equalsZero := Expr.binary .eq parameter (.lit (big 0))
def decrement := Expr.binary .sub parameter (.lit (big 1))
def fn (b : Bool) : Decl := ⟨name b,["n"],true,[
  .branch equalsZero (.block [.ret (.lit (flag b))]) .skip,
  .ret (.call (.ident (name (!b))) [decrement])]⟩
def idOf (b : Bool) := if b then 1 else 2

theorem flip (b : Bool) (n : Nat) : test (!b) n = test b (n+1) := by
  unfold test
  rw [Nat.add_mod n 1 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> cases b <;> rfl

theorem lower (b : Bool) : Ranked m contracts rank (fn b) (spec b) := by
  unfold spec
  refine ranked_single rfl ?_ (fun _ _ h => by cases h; rfl) ?_
  · exact single_live (x := 0) trivial trivial
  intro h r n _ calls
  cases n with
  | zero =>
    cases b <;> exact ⟨_,_,.read (.read (.write (.read (.write .done)))),rfl,rfl⟩
  | succ n =>
    let s : World := ⟨h,[Env.params ["n"] [encode (n+1)]],r⟩
    have input : Runs (guarded m contracts) (eval m parameter) s (.ok (encode (n+1))) s :=
      .localValue rfl
    have guard : Runs (guarded m contracts) (eval m equalsZero) s (.ok (flag false)) s := by
      exact Runs.binary (y := big 0) input rfl .done rfl
    have sub : Runs (guarded m contracts) (eval m decrement) s (.ok (encode n)) s := by
      refine Runs.binary (y := big 1) input rfl .done ?_
      change some (Except.ok (ε := Abrupt) (big (((n+1 : Nat) : Int) - 1))) = _
      rw [Int.natCast_succ,Int.add_sub_cancel]
      rfl
    have found : Module.functionAt m (idOf (!b)) = some (fn (!b)) := by cases b <;> rfl
    have listed : contractAt contracts (idOf (!b)) = some (spec (!b)) := by cases b <;> rfl
    have smaller : rank (fn (!b)) h .undef [encode n] < rank (fn b) h r [encode (n+1)] := by
      change ((n : Int).toNat) < ((n+1 : Nat) : Int).toNat
      rw [Int.toNat_natCast,Int.toNat_natCast]
      exact Nat.lt_succ_self _
    obtain ⟨out,t,call,post,_,_⟩ := calls.invoke (s := s) (r := .undef) (args := [encode n])
      found listed ⟨n,rfl,trivial⟩ smaller
    have result := post.2 n rfl trivial
    subst out
    apply wp.statement (t := s) (Runs.branch guard .done)
    refine ⟨_,_,Runs.returned ?_,post.1,congrArg Except.ok (flip b n)⟩
    exact Runs.namedCall (by cases b <;> rfl) (sub.argumentsCons .done) call

theorem checked : Verified m contracts := by
  have all : Ranking m contracts rank m contracts :=
    .cons (lower true) (.cons (lower false) .nil)
  exact all.verified (by intro h; cases h) (by decide +kernel)
end UserProof
