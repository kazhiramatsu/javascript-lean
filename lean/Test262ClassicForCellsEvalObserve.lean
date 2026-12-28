import Test262ClassicForCellsEvalRun
import ObjectArrayCreate

/-!
After the last three Script assignments each closure resolves the current value. The triple-returning functions create a dense array and read its own data descriptor for each indexed comparison. Diagnostic string positions do not determine the binding order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForCellsEval
open ForOf (Scalar)
open ForOf.Lexical (Answer Atom Memory Closure globals load)
open ClassicForCells (Site)
open JsProof.Objects.Assign (indexKey)

def memory (x : Scalar) : Memory := ⟨.initialized (.primitive x.datum),[]⟩

def restore (p : Plan) (final : Triple) : State :=
  {(result p).state with vars := final}

def atSite (s : State) (which : Site) (v : Scalar) : Option Answer :=
  match which with
  | .outside => load (memory v) globals
  | _ => do
    let c ← ClassicForCells.lookup which s.envs
    c.invoke (memory v)

def cellSites := [Site.before,.test,.body,.update]

theorem addresses (p : Plan) :
    (result p).state.envs = [(.update,global),(.body,global),(.test,global),(.before,global)] := by
  cases p <;> rfl

theorem reads {which : Site} (ok : which ∈ cellSites) (p : Plan) (v : Scalar) (t : Triple) :
    atSite (restore p t) which v = some (.normal (.primitive v.datum)) := by
  unfold cellSites at ok
  rw [List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons] at ok
  rcases ok with rfl | rfl | rfl | rfl | bad
  all_goals first | cases bad | cases p <;> rfl

def tripleSlots (a b c : Atom) : Objects.Arrays.Slots := [some a,some b,some c]

def fields (s : State) (which : Site) : Option Objects.Object := do
  let .normal x ← atSite s which s.vars.x | none
  let .normal y ← atSite s which s.vars.y | none
  let .normal z ← atSite s which s.vars.z | none
  Objects.Arrays.literal (some 1) (tripleSlots x y z)

def element (s : State) (which : Site) (i : Nat) : Option Answer := do
  let o ← fields s which
  let some (.data v _ _ _) := o.own (indexKey i) | none
  pure (.normal v)

theorem elements (p : Plan) (final : Triple) {which : Site} (ok : which ∈ cellSites) :
    let s := restore p final
    element s which 0 = some (.normal (.primitive final.x.datum)) ∧
    element s which 1 = some (.normal (.primitive final.y.datum)) ∧
    element s which 2 = some (.normal (.primitive final.z.datum)) := by
  have call := reads ok p
  have returned :
      fields (restore p final) which = some (Objects.Arrays.build (some 1) 3
        (tripleSlots (.primitive final.x.datum) (.primitive final.y.datum)
          (.primitive final.z.datum))) := by
    rw [fields,call,call,call]
    rfl
  dsimp only
  rw [element,element,element,returned]
  exact ⟨rfl,rfl,rfl⟩

def three (s : State) (which : Site) :=
  [element s which 0,element s which 1,element s which 2]

def calls (p : Plan) (final : Triple) : List (Option Answer) :=
  let s := restore p final
  match p with
  | .head .. => (cellSites ++ [Site.outside]).map fun site => atSite s site s.vars.x
  | .body .. => cellSites.flatMap (three s)

def answers (p : Plan) (final : Triple) : List Answer :=
  let answer := fun (v : Scalar) => Answer.normal (.primitive v.datum)
  match p with
  | .head .. => List.replicate 5 (answer final.x)
  | .body .. =>
    let vs := [answer final.x,answer final.y,answer final.z]
    vs ++ vs ++ vs ++ vs

theorem late (p : Plan) (final : Triple) : calls p final = (answers p final).map some := by
  cases p <;> rfl

structure Program where
  plan : Plan
  final : Triple
  expected : List Answer
  deriving Lean.ToExpr

def check (p : Program) := decide (answers p.plan p.final = p.expected)

structure Observed (p : Program) : Prop where
  ran : ClassicFor.Execution (loop p.plan) [] 2 start (result p.plan)
  captured : (result p.plan).state.envs =
    [(.update,global),(.body,global),(.test,global),(.before,global)]
  witness : calls p.plan p.final = (answers p.plan p.final).map some
  matched : answers p.plan p.final = p.expected

theorem check_iff {p} : check p = true ↔ Observed p :=
  ⟨fun h => ⟨execution _,addresses _,late _ _,of_decide_eq_true h⟩,fun h => decide_eq_true h.matched⟩

theorem actual {p} (ok : Observed p) : calls p.plan p.final = p.expected.map some :=
  ok.witness.trans (congrArg (List.map some) ok.matched)

end JsProof.Test262.ClassicForCellsEval
