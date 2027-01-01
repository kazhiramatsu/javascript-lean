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

def first : Decl := ⟨"ratio.mjs:quotient",["x"],true,Graph.install ratio ++ [.ret (.binary .div (.lit (big 120)) (.ident "x"))]⟩

theorem goodFirst : Satisfies m contracts first quotient := by
  refine ⟨rfl,bigint_live (z := 1) (by decide),?_⟩
  apply bigint_body
  intro h r x nz
  apply (Graph.body_iff (xs := ratio)).mpr
  refine ⟨_,⟨h,[Graph.extend ratio (Env.params ["x"] [big x])],r⟩,Runs.returned ?_,rfl,rfl⟩
  exact Runs.binary (x := big 120) (y := big x) (u := ⟨h,[Graph.extend ratio (Env.params ["x"] [big x])],r⟩)
    .done rfl (.localValue rfl) (div_big _ _ nz)

def second : Decl := ⟨"invoke.mjs:apply", ["fn","x"], true, Graph.install invoke ++
  [.ret (.call (.ident "fn") [.ident "x"])]⟩

theorem goodApply : Satisfies m contracts second applySpec := by
  refine ⟨rfl,?_,?_⟩
  · refine Contract.witness (args := [.object 2,big 1]) ?_ ⟨1,rfl,by decide⟩
    intro v mem
    cases mem with
    | head => exact ⟨_,rfl⟩
    | tail _ mem => cases List.mem_singleton.mp mem; trivial
  · rintro h r _ ⟨x,rfl,nz⟩
    apply (Graph.body_iff (xs := invoke)).mpr
    apply wp.read.mpr
    apply wp.read.mpr
    refine wp.next (goodFirst.invoke (id := 2) (args := [big x]) (r := .undef)
      rfl rfl ⟨x,rfl,nz⟩) ?_
    rintro out t ⟨post,_,_⟩
    have same := post.1
    have result := post.2 x rfl nz
    subst out
    apply wp.done.mpr
    refine ⟨same,?_⟩
    intro y eq
    cases eq
    rfl

def third : Decl := ⟨"linked.mjs:safe",["x"],true,Graph.install client ++ [
  .branch (.binary .eq (.ident "x") (.lit (big 0))) (.block [.ret (.lit (big 0))]) .skip,
  .ret (.call (.ident "apply") [.ident "inverse",.ident "x"])]⟩

theorem goodSafe : Satisfies m contracts third safe := by
  refine ⟨rfl,bigint_live (z := 0) trivial,?_⟩
  apply bigint_body
  intro h r x _
  apply (Graph.body_iff (xs := client)).mpr
  by_cases zero : x = 0
  · subst x
    exact ⟨_,_,.read (.read (.write (.read (.write .done)))),rfl,rfl⟩
  · let start : World := ⟨h,[Graph.extend client (Env.params ["x"] [big x])],r⟩
    have test : Runs (guarded m contracts)
        (eval m (.binary .eq (.ident "x") (.lit (big 0)))) start (.ok (flag false)) start := by
      refine Runs.binary (x := big x) (y := big 0) (u := start)
        (.localValue rfl) rfl .done ?_
      change some (Except.ok (ε := Abrupt) (flag (decide (x = 0)))) = _
      rw [decide_eq_false zero]
    apply wp.statement (t := start)
    · exact Runs.branch test .done
    apply wp.read.mpr
    apply wp.read.mpr
    apply wp.read.mpr
    refine wp.next (goodApply.invoke (id := 3) (args := [.object 2,big x]) (r := .undef)
      rfl rfl ⟨x,rfl,zero⟩) ?_
    rintro out t ⟨post,_,_⟩
    have result := post.2 x rfl
    subst out
    apply wp.done.mpr
    refine ⟨post.1,?_⟩
    rw [ite_eq_right zero]

theorem checked : Verified m contracts :=
  ⟨(by intro impossible; cases impossible), (by decide +kernel),
    .cons goodSafe (.cons goodFirst (.cons goodApply .nil))⟩

end UserProof
