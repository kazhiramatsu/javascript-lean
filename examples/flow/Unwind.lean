import FlowInput

/-!
Every nonnegative BigInt is returned unchanged, for all initial heaps
and receivers. Each frame adds one after its recursive call returns.
The proof also determines the least request budget of each body. A
single finite bound cannot establish this contract for all inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace UserProof
open JsProof.Flow FlowInput Conditions

abbrev fn := program[0]'(by decide +kernel)
def encode (n : Nat) := big n
def spec := single "unwind" encode (fun _ => True) (fun n => .ok (encode n))
def contracts : Contracts := [spec]
abbrev machine := guarded program contracts
abbrev initial (h : Heap) (r : Val) (n : Nat) := start fn h r [encode n]

def input := Expr.ident "n"
def test := Expr.binary .eq input (.lit (big 0))
def dec := Expr.binary .sub input (.lit (big 1))
def one := Expr.lit (big 1)
def step := Expr.call (.ident "unwind") [dec]
def stop := Stmt.branch test (.block [.ret (.lit (big 0))]) .skip

theorem precise (h : Heap) (r : Val) (n : Nat) :
    Depth machine (code program fn) (initial h r n) (.ok (encode n)) (initial h r n) n := by
  induction n generalizing r with
  | zero =>
    intro k post
    exact ⟨fun sat => ⟨Nat.zero_le _,sat⟩,fun sat => sat.2⟩
  | succ n ih =>
    let s := initial h r (n+1)
    have recCall : Depth machine (.send (.invoke 1 .undef [encode n])) s (.ok (encode n)) s (n+1) :=
      Depth.invoke (fn := fn) (c := spec) (t := initial h .undef n)
        rfl rfl rfl ⟨n,rfl,trivial⟩ (ih .undef)
    have skip : Depth machine (exec program stop) s (.ok ()) s 0 :=
      .immediate ⟨rfl,rfl⟩
    have args : Depth machine (arguments program [dec]) s (.ok [encode n]) s 0 := by
      apply Depth.immediate
      refine ⟨?_,rfl⟩
      change Except.ok (ε := Abrupt) [big (((n+1 : Nat) : Int) - 1)] = _
      rw [Int.natCast_succ,Int.add_sub_cancel]
      rfl
    have call : Depth machine (eval program step) s (.ok (encode n)) s (n+1) := by
      have named := Depth.namedCall (name := "unwind") rfl args recCall
      rw [Nat.max_eq_right (Nat.zero_le _)] at named
      exact named
    have first : Depth machine (eval program one) s (.ok (big 1)) s 0 := .done
    have add : primitiveBinary .add (big 1) (encode n) = some (.ok (encode (n+1))) := by
      change some (Except.ok (ε := Abrupt) (big (1 + (n : Int)))) = some (.ok (big (↑(n+1 : Nat))))
      rw [Int.natCast_succ,Int.add_comm]
    have body := Depth.returned (rest := []) (Depth.binary first rfl call add)
    have full := Depth.statement skip body
    rw [Nat.max_eq_right (Nat.zero_le _),Nat.max_eq_right (Nat.zero_le _)] at full
    exact full

theorem noUniformBound (h : Heap) (receiver : Val) :
    ¬ ∃ k, ∀ n, check machine k (code program fn)
      (target spec h receiver [encode n]) (initial h receiver n) := by
  apply no_uniform
  intro k
  exact ⟨k+1,_,_,_,precise h receiver (k+1),Nat.lt_succ_self k⟩

theorem checked : Verified program contracts := by
  apply Conditions.verified.mp
  refine ⟨(by intro h; cases h),(by decide +kernel),rfl,?_,?_,trivial⟩
  · exact single_live (x := 0) trivial trivial
  · rintro h r _ ⟨n,rfl,_⟩
    refine ⟨n,(precise h r n n _).mpr ⟨Nat.le_refl _,rfl,?_⟩⟩
    intro y same _
    have eq : n = y := by cases (List.cons.inj same).1; rfl
    rw [eq]

end UserProof
