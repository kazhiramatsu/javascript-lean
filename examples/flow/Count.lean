import FlowInput
namespace UserProof
open JsProof.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

abbrev m := FlowInput.program
def encode (n : Nat) := big n
def contracts : Contracts := [single "count" encode (fun _ => True) (fun n => .ok (encode n))]
abbrev sys := guarded m contracts
def test := Expr.binary .gt (.ident "x") (.lit (big 0))
def body := Stmt.block [
  .expr (.assign (.ident "total") (.binary .add (.ident "total") (.lit (big 1)))),
  .expr (.assign (.ident "x") (.binary .sub (.ident "x") (.lit (big 1))))]

def state (h : Heap) (r : Val) (n : Nat) (a : Int) : World :=
  ⟨h,[[⟨"total",big a,true⟩,⟨"x",encode n,true⟩]],r⟩

def inside (h : Heap) (r : Val) (n : Nat) (a : Int) : World :=
  let s := state h r n a
  {s with frames := [] :: s.frames}

theorem decrease (h : Heap) (r : Val) (k : Nat) (a : Int) :
    Runs sys (exec m body) (state h r (k+1) a) (.ok ()) (state h r k (a+1)) := by
  apply Runs.block (localFrame := [])
  apply Runs.sequence (u := inside h r (k+1) (a+1))
  · refine Runs.discard (v := big (a+1)) ?_
    refine Runs.assignLocal (t := inside h r (k+1) a) ?_ rfl
    exact Runs.binary (x := big a) (y := big 1) (u := inside h r (k+1) a)
      (.localValue rfl) rfl .done rfl
  · apply Runs.sequence (u := inside h r k (a+1))
    · refine Runs.discard (v := encode k) ?_
      refine Runs.assignLocal (t := inside h r (k+1) (a+1)) ?_ rfl
      refine Runs.binary (x := encode (k+1)) (y := big 1) (u := inside h r (k+1) (a+1))
        (.localValue rfl) rfl .done ?_
      change some (Except.ok (ε := Abrupt) (big (((k+1 : Nat) : Int) - 1))) = _
      rw [Int.natCast_succ,Int.add_sub_cancel]
      rfl
    · exact .done

def inv (h : Heap) (r : Val) (n k : Nat) (w : World) :=
  ∃ a, w = state h r k a ∧ a + (k : Int) = (n : Int)

def post (h : Heap) (r : Val) (n : Nat) : Post World Reply :=
  fun out t => out = .ok .undef ∧ t = state h r 0 n

theorem countdown (h : Heap) (r : Val) (n : Nat) :
    wp sys (.send (.iterate test body none)) (post h r n) (state h r n 0) := by
  refine Loop.total (inv := inv h r n) (n := n) ?_ ⟨0,rfl,Int.zero_add _⟩
  rintro k _ ⟨a,rfl,sum⟩
  cases k with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero] at sum
    subst a
    exact ⟨_,_,.read .done,rfl,rfl⟩
  | succ k =>
    have guard : Runs sys (eval m test) (state h r (k+1) a) (.ok (flag true)) (state h r (k+1) a) := by
      refine Runs.binary (x := encode (k+1)) (y := big 0) (u := state h r (k+1) a)
        (.localValue rfl) rfl .done ?_
      change some (Except.ok (ε := Abrupt) (flag (decide (0 < ((k+1 : Nat) : Int))))) = _
      rw [decide_eq_true (Int.natCast_pos.mpr (Nat.succ_pos k))]
    refine ⟨_,_,guard,_,_,decrease h r k a,k,Nat.lt_succ_self _,a+1,rfl,?_⟩
    rw [Int.natCast_succ] at sum
    rw [Int.add_assoc,Int.add_comm 1]
    exact sum

theorem checked : Verified m contracts := by
  refine ⟨(by intro h; cases h), (by decide +kernel),.cons ⟨rfl,?_,?_⟩ .nil⟩
  · exact single_live (x := 0) trivial trivial
  · apply single_body (fun _ _ e => by cases e; rfl)
    intro h r n _
    obtain ⟨out,t,run,eq,fin⟩ := countdown h r n
    subst out t
    apply wp.statement (t := state h r n 0) (.read (.write .done))
    apply wp.statement (t := state h r 0 n) (Runs.iterate run)
    exact ⟨_,_,.read .done,rfl,rfl⟩
end UserProof
