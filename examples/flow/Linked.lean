import FlowInput

open JsProof.Flow
namespace UserProof
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def quotient := bigint "ratio.mjs:quotient" (fun x => x ≠ 0) (fun x => (120 : Int).tdiv x)

def applySpec : Contract where
  name := "invoke.mjs:apply"
  pre := fun _ _ args => ∃ x, args = [.object 2,big x] ∧ x ≠ 0
  post := fun h _ args out t => t = h ∧ ∀ x, args = [.object 2,big x] →
    out = .ok (big ((120 : Int).tdiv x))

def safe := bigint "linked.mjs:safe" (fun _ => True)
  (fun x => if x = 0 then 0 else (120 : Int).tdiv x)

def contracts : Contracts := [safe, quotient, applySpec]

abbrev m := FlowInput.program

def ratio : Graph.Bindings := [("quotient",2)]
def invoke : Graph.Bindings := [("apply",3)]
def client : Graph.Bindings := [("inverse",2),("apply",3),("safe",1)]

-- Fix the list element type before elaborating the recursive statement
-- literals. This avoids the costly overloaded append search in the driver.
def first : Decl := ⟨"ratio.mjs:quotient",["x"],true,List.append (Graph.install ratio)
  [.ret (.binary .div (.lit (big 120)) (.ident "x"))]⟩

theorem goodFirst : Satisfies m contracts first quotient := by
  refine ⟨rfl,bigint_live (z := 1) (by decide),?_⟩
  apply bigint_body
  intro h r x nz
  apply (Graph.body_iff (xs := ratio)).mpr
  refine ⟨_,⟨h,[Graph.extend ratio (Env.params ["x"] [big x])],r⟩,Runs.returned ?_,rfl,rfl⟩
  exact Runs.binary (x := big 120) (y := big x) (u := ⟨h,[Graph.extend ratio (Env.params ["x"] [big x])],r⟩)
    .done rfl (.localValue rfl) (div_big _ _ nz)

def second : Decl := ⟨"invoke.mjs:apply", ["fn","x"], true, List.append (Graph.install invoke)
  [.ret (.call (.ident "fn") [.ident "x"])]⟩

abbrev sys := guarded m contracts

/-- Compose a call whose callee contract fixes the return and leaves
the heap unchanged. The callee also restores the caller's frame stack. -/
theorem invoke_at {fn : Decl} {contract : Contract} {id : Nat}
    {args : List Val} (s : World) (v : Val) (good : Satisfies m contracts fn contract)
    (found : Module.functionAt m id = some fn) (listed : contractAt contracts id = some contract)
    (enabled : contract.pre s.heap .undef args)
    (result : ∀ out h, contract.post s.heap .undef args out h → h = s.heap ∧ out = .ok v) :
    Runs sys (.send (.invoke id .undef args)) s (.ok v) s := by
  obtain ⟨out,t,ran,post,frames,receiver⟩ := good.invoke found listed enabled
  obtain ⟨heap,eq⟩ := result out t.heap post
  have same : t = s := by cases s; cases t; cases heap; cases frames; cases receiver; rfl
  rw [same,eq] at ran
  exact ran

theorem goodApply : Satisfies m contracts second applySpec := by
  refine ⟨rfl,?_,?_⟩
  · refine Contract.witness (args := [.object 2,big 1]) ?_ ⟨1,rfl,by decide⟩
    intro v mem
    cases mem with
    | head => exact ⟨_,rfl⟩
    | tail _ mem => cases List.mem_singleton.mp mem; trivial
  · rintro h r _ ⟨x,rfl,nz⟩
    apply (Graph.body_iff (xs := invoke)).mpr
    let s : World := ⟨h,[Graph.extend invoke (Env.params ["fn","x"] [.object 2,big x])],r⟩
    have call := invoke_at (id := 2) (args := [big x]) s (big ((120 : Int).tdiv x))
      goodFirst rfl rfl ⟨x,rfl,nz⟩ (fun _ _ post => bigint_result nz post)
    have args : Runs sys (arguments m [.ident "x"]) s (.ok [big x]) s :=
      Runs.argumentsCons (u := s) (.localValue rfl) .done
    refine ⟨_,s,Runs.returned (Runs.namedCall rfl args call),rfl,?_⟩
    intro y eq
    cases eq
    rfl

def third : Decl := ⟨"linked.mjs:safe",["x"],true,List.append (Graph.install client) [
  .branch (.binary .eq (.ident "x") (.lit (big 0))) (.block [.ret (.lit (big 0))]) .skip,
  .ret (.call (.ident "apply") [.ident "inverse",.ident "x"])]⟩

def frame (h : Heap) (r : Val) (x : Int) : World :=
  ⟨h,[Graph.extend client (Env.params ["x"] [big x])],r⟩

def guardExpr : Expr := .binary .eq (.ident "x") (.lit (big 0))
def whenZero : Stmt := .branch guardExpr (.block [.ret (.lit (big 0))]) .skip

theorem guard_value (h : Heap) (r : Val) (x : Int) :
    Runs sys (eval m guardExpr) (frame h r x) (.ok (flag (decide (x = 0)))) (frame h r x) :=
  Runs.binary (x := big x) (y := big 0) (u := frame h r x) (.localValue rfl) rfl .done rfl

theorem at_zero (h : Heap) (r : Val) :
    Runs sys (exec m whenZero) (frame h r 0) (.error (.ret (big 0))) (frame h r 0) := by
  apply Runs.branch (guard_value h r 0)
  apply Runs.block (localFrame := [])
  exact .abrupt .done

theorem nonzero_call (h : Heap) (r : Val) (x : Int) (nonzero : x ≠ 0) :
    Runs sys (eval m (.call (.ident "apply") [.ident "inverse",.ident "x"]))
      (frame h r x) (.ok (big ((120 : Int).tdiv x))) (frame h r x) := by
  let s := frame h r x
  have call := invoke_at (id := 3) (args := [.object 2,big x]) s (big ((120 : Int).tdiv x))
    goodApply rfl rfl ⟨x,rfl,nonzero⟩ (fun _ _ post => ⟨post.1,post.2 x rfl⟩)
  refine Runs.namedCall rfl ?_ call
  exact Runs.argumentsCons (u := s) (.localValue rfl)
    (Runs.argumentsCons (u := s) (.localValue rfl) .done)

theorem goodSafe : Satisfies m contracts third safe := by
  refine ⟨rfl,bigint_live (z := 0) trivial,?_⟩
  apply bigint_body
  intro h r x _
  apply (Graph.body_iff (xs := client)).mpr
  by_cases zero : x = 0
  · subst x
    exact ⟨_,_,Runs.earlyReturn (at_zero h r),rfl,rfl⟩
  · have test := guard_value h r x
    rw [decide_eq_false zero] at test
    apply wp.statement (t := frame h r x) (Runs.branch test .done)
    refine ⟨_,_,Runs.returned (nonzero_call h r x zero),rfl,?_⟩
    rw [ite_eq_right zero]

theorem checked : Verified m contracts :=
  ⟨(by intro impossible; cases impossible), (by decide +kernel),
    .cons goodSafe (.cons goodFirst (.cons goodApply .nil))⟩

end UserProof
