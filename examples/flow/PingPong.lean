import FlowInput

/-!
The same local import alias resolves to a different declaration on each
side of a cycle. All BigInts are admitted. The postcondition can hold only
for a nonnegative input, so partial correctness proves that negative
inputs keep running. A separate induction proves termination otherwise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
namespace UserProof
open JsProof.Flow FlowInput Conditions

def slot (b : Bool) := if b then 1 else 2
def own (b : Bool) := if b then "ping" else "pong"
def full (b : Bool) := if b then "ping.mjs:ping" else "pong.mjs:pong"
def bindings (b : Bool) : Graph.Bindings := [("next",slot (!b)),(own b,slot b)]

def guard := Expr.binary .eq (.ident "x") (.lit (big 0))
def sub := Expr.binary .sub (.ident "x") (.lit (big 1))
def first := Stmt.branch guard (.block [.ret (.lit (big 0))]) .skip
def tail := Stmt.ret (.call (.ident "next") [sub])
def decl (b : Bool) : Decl :=
  ⟨full b,["x"],true,Graph.install (bindings b) ++ [first,tail]⟩

def spec (b : Bool) : Contract where
  name := full b
  pre _ _ args := ∃ x, args = [big x]
  post h _ args out t := t = h ∧ out = .ok (big 0) ∧ ∀ x, args = [big x] → 0 ≤ x

def contracts := [spec true,spec false]

theorem live (b : Bool) : (spec b).live program :=
  Contract.witness (args := [big 0]) (fun _ mem => by cases List.mem_singleton.mp mem; trivial)
    ⟨0,rfl⟩

theorem found (b : Bool) : Module.functionAt program (slot b) = some (decl b) := by
  cases b <;> rfl

theorem listed (b : Bool) : contractAt contracts (slot b) = some (spec b) := by
  cases b <;> rfl

def state (b : Bool) (h : Heap) (r : Val) (x : Int) : World :=
  ⟨h,[Graph.extend (bindings b) (Env.params ["x"] [big x])],r⟩

abbrev silent := Partial.silent (expand program)

theorem resolve (b : Bool) (h : Heap) (r : Val) (x : Int) :
    Module.lookup program (state b h r x) "next" = some (.object (slot (!b))) := by
  cases b <;> rfl

theorem step (b : Bool) (h : Heap) (r : Val) {x : Int} (nz : x ≠ 0) :
    Runs silent (exec program first) (state b h r x) (.ok ()) (state b h r x) := by
  let s := state b h r x
  have test : Runs silent (eval program guard) s (.ok (flag false)) s := by
    refine Runs.binary (x := big x) (y := big 0) (u := s)
      (.localValue (by cases b <;> rfl)) rfl .done ?_
    change some (Except.ok (ε := Abrupt) (flag (decide (x = 0)))) = _
    rw [decide_eq_false nz]
  exact Runs.branch test .done

theorem actuals (b : Bool) (h : Heap) (r : Val) (x : Int) :
    Runs silent (arguments program [sub]) (state b h r x) (.ok [big (x-1)]) (state b h r x) :=
  Runs.argumentsCons (u := state b h r x)
    (Runs.binary (x := big x) (y := big 1) (u := state b h r x)
      (.localValue (by cases b <;> rfl)) rfl .done rfl) .done

theorem body (b : Bool) : Partial.Body program contracts Partial.empty (decl b) (spec b) := by
  rintro h r args ⟨x,rfl⟩
  apply (Partial.Local.installed (xs := bindings b)).mpr
  by_cases zero : x = 0
  · subst x
    have result : Runs silent (Act.finishCall (execList program [first,tail]))
        (state b h r 0) (.ok (big 0)) (state b h r 0) := by
      cases b <;> exact .read (.read (.write (.read (.write .done))))
    apply (Partial.Local.silent_iff result).mpr
    refine ⟨rfl,rfl,?_⟩
    intro y eq
    cases (List.cons.inj eq).1
    exact Int.le_refl 0
  · apply Partial.Local.statement (step b h r zero)
    apply Partial.Local.returned
    apply Partial.Local.namedCall (resolve b h r x) (actuals b h r x)
    apply Partial.call (found (!b)) (listed (!b)) rfl ⟨x-1,rfl⟩
    rintro out t ⟨⟨same,answer,nonnegative⟩,_,_⟩
    refine ⟨big 0,answer,same,rfl,?_⟩
    intro y eq
    cases (List.cons.inj eq).1
    exact Int.le_trans (nonnegative _ rfl) (Int.sub_le_self _ (by decide))

theorem checked : Partial.Checked program contracts := by
  have rows : Partial.Rows program contracts Partial.empty program contracts :=
    .cons rfl (live true) (body true) (.cons rfl (live false) (body false) .nil)
  exact rows.checked (by intro eq; cases eq) (by decide +kernel)

theorem negative (b : Bool) (s : World) (r : Val) {x : Int} (lt : x < 0) :
    VM.Spins (expand program) (VM.start (entryCall (slot b) r [big x]) s) := by
  have safe := checked.invoke (s := s) (r := r) (args := [big x])
    (found b) (listed b) ⟨x,rfl⟩
  apply safe.spins_iff.mpr
  rintro ⟨_,_,_,post,_,_⟩
  exact Int.not_le.mpr lt (post.2.2 x rfl)

theorem finishes (b : Bool) (s : World) (r : Val) (n : Nat) :
    wp (system program) (entryCall (slot b) r [big n]) (fun out t => out = .ok (big 0) ∧ t = s) s := by
  induction n generalizing b s r with
  | zero =>
    refine wp.send_iff.mpr ⟨trivial,?_⟩
    change wp _ (expand program (.invoke (slot b) r [big 0])) _ _
    rw [JsProof.Flow.expand,found]
    apply wp.enter.mpr
    apply (Graph.body_iff (xs := bindings b)).mpr
    cases b <;> exact ⟨_,_,.read (.read (.write (.read (.write .done)))),rfl,rfl⟩
  | succ n ih =>
    refine wp.send_iff.mpr ⟨trivial,?_⟩
    change wp _ (expand program (.invoke (slot b) r [big (n+1 : Nat)])) _ _
    rw [JsProof.Flow.expand,found]
    apply wp.enter.mpr
    apply (Graph.body_iff (xs := bindings b)).mpr
    have nz : ((n+1 : Nat) : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)
    apply wp.statement (step b s.heap r nz).erase
    let u := state b s.heap r (n+1 : Nat)
    obtain ⟨out,t,ran,rfl,rfl⟩ := ih (!b) u .undef
    have args := (actuals b s.heap r (n+1 : Nat)).erase
    have subOne : ((n+1 : Nat) : Int) - 1 = n := by
      rw [Int.natCast_succ,Int.add_sub_cancel]
    rw [subOne] at args
    exact ⟨_,u,Runs.returned (Runs.namedCall (resolve _ _ _ _) args ran),rfl,rfl⟩

/-- Exact return domain and final state of either exported function. -/
theorem returns_iff (b : Bool) (s : World) (r : Val) (x : Int) (out : Reply) (t : World) :
    Runs (system program) (entryCall (slot b) r [big x]) s out t ↔
      0 ≤ x ∧ out = .ok (big 0) ∧ t = s := by
  by_cases good : 0 ≤ x
  · have w := finishes b s r x.toNat
    rw [Int.toNat_of_nonneg good] at w
    obtain ⟨_,_,ran,rfl,rfl⟩ := w
    exact ⟨fun other => ⟨good,other.deterministic ran⟩,
      fun ⟨_,same,last⟩ => same.symm ▸ last.symm ▸ ran⟩
  · exact ⟨fun ran => False.elim ((negative b s r (Int.not_le.mp good)).no_result ran),
      fun result => False.elim (good result.1)⟩

theorem spins_iff (b : Bool) (s : World) (r : Val) (x : Int) :
    VM.Spins (expand program) (VM.start (entryCall (slot b) r [big x]) s) ↔ x < 0 :=
  ⟨fun spin => Int.not_le.mp (fun h => spin.no_result
      ((returns_iff b s r x _ _).mpr ⟨h,rfl,rfl⟩)),negative b s r⟩

end UserProof
