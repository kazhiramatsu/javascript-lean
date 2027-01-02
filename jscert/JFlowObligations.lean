import JFlowAssembly
import FlowAdequacy

/-!
Check independent specifications against a linked module. Each reached
call demands the precondition of its actual destination. After a failure
or an unselected branch there is no such demand. No call is justified
by the caller's postcondition.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Obligations
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers CallArguments Assembly Arguments Require
variable {m ds : Module} {n : Nat} {cs rest : Contracts}
  {fn : Flow.Decl} {p : Procedure m fn} {c : Flow.Contract} {x y : String}

/-- The witness for a precondition must describe the actual arguments.
The proof then supplies the path-specific permissions and required answer. -/
structure Claim (cs : Contracts) (p : Procedure m fn) (c : Flow.Contract) : Prop where
  named : c.name = fn.name
  live : c.live m
  answer : ∀ heap r args, c.pre heap r args →
    ∃ input more, args = pack fn.params input ++ more ∧ p.code.needs cs heap input ∧
      c.post heap r args (Exponent.result (p.code.compute input)) heap

theorem Claim.satisfies (goal : Claim cs p c) : Satisfies m cs fn c := by
  refine ⟨goal.named,goal.live,?_⟩
  intro h r args pre
  obtain ⟨input,more,rfl,calls,post⟩ := goal.answer h r args pre
  obtain ⟨_,ran,same⟩ := p.enter h r input more calls
  exact ⟨_,_,ran,by dsimp only; rwa [same]⟩

inductive All {m : Module} (cs : Contracts) : {ds : Module} → Collection m ds → Contracts → Prop where
  | nil : All cs .nil []
  | cons {fn : Flow.Decl} {tail : Module} {p : Procedure m fn} {items : Collection m tail}
      {c : Flow.Contract} {more : Contracts} :
      Claim cs p c → All cs items more → All cs (.cons p items) (c :: more)

theorem checks {items : Collection m ds} (goals : All cs items rest) : Checks m cs ds rest := by
  induction goals with
  | nil => exact .nil
  | cons one _ tail => exact .cons one.satisfies tail

theorem verified (ok : accepts n m = true) (goals : All cs (collection ok) cs) :
    Verified m cs :=
  ⟨(closed ok).nonempty,(closed ok).distinct,checks goals⟩

theorem checked {src : String} (ok : accepts n (declarations src) = true)
    (goals : All cs (collection ok) cs) : ModuleResult src (declarations src) cs :=
  (verified ok goals).result (binding ok)

def Domain (fn : Flow.Decl) (c : Flow.Contract) : Prop :=
  ∀ h r xs, c.pre h r xs → ∃ input extra, xs = pack fn.params input ++ extra

theorem necessary (sat : Satisfies m cs fn c) (proc : Procedure m fn)
    {h : Heap} {r : Val} {input : InputsByName} {more : List Val}
    (pre : c.pre h r (pack fn.params input ++ more)) :
    proc.code.needs cs h input ∧ c.post h r (pack fn.params input ++ more)
      (Exponent.result (proc.code.compute input)) h := by
  obtain ⟨out,last,ran,post⟩ := sat.body h r _ pre
  have need := proc.required (h := h) (input := input) (extra := more) ran
  obtain ⟨t,actual,same⟩ := proc.enter h r input more need
  obtain ⟨rfl,rfl⟩ := ran.deterministic actual
  rw [same] at post
  exact ⟨need,post⟩

theorem Claim.iff :
    Claim cs p c ↔ Satisfies m cs fn c ∧ Domain fn c := by
  constructor
  · intro goal
    refine ⟨goal.satisfies,?_⟩
    intro h r xs pre
    obtain ⟨input,extra,eq,_⟩ := goal.answer h r xs pre
    exact ⟨input,extra,eq⟩
  · rintro ⟨sat,covered⟩
    refine ⟨sat.named,sat.live,?_⟩
    intro h r xs pre
    obtain ⟨input,extra,rfl⟩ := covered h r xs pre
    exact ⟨input,extra,rfl,necessary sat p pre⟩

inductive Domains : Module → Contracts → Prop where
  | nil : Domains [] []
  | cons {d : Flow.Decl} {spec : Flow.Contract} {tail : Module} {more : Contracts} :
      Domain d spec → Domains tail more → Domains (d::tail) (spec::more)

theorem All.domains {items : Collection m ds} (goals : All cs items rest) :
    Domains ds rest := by
  induction goals with
  | nil => exact .nil
  | cons one _ tail => exact .cons (Claim.iff.mp one).2 tail

theorem All.of_checks {items : Collection m ds} (file : Checks m cs ds rest)
    (domains : Domains ds rest) : All cs items rest := by
  induction file with
  | nil => cases items; exact .nil
  | cons sat _ ih =>
    cases items with
    | cons =>
      cases domains with
      | cons head tail => exact .cons (Claim.iff.mpr ⟨sat,head⟩) (ih tail)

/-- On the stated input domain the generated conditions are necessary
and sufficient for correctness of the original JavaScript module. -/
theorem exact {src : String} (parsed : Flow.parse src = .ok m)
    (ok : accepts n m = true) :
    All cs (collection ok) cs ↔ ModuleResult src m cs ∧ Domains m cs :=
  ⟨fun goals => ⟨(verified ok goals).result parsed,goals.domains⟩,
    fun ⟨file,domains⟩ => All.of_checks file.verified.declarations domains⟩

/-- The caller can exhibit a failing input by looking up the obligations
of a single function. No proof about the other functions is needed. -/
def rows (cs : Contracts) (h : Heap) (input : InputsByName) :
    {ds : Module} → Collection m ds → List (List Val × Prop)
  | _, .nil => []
  | d::_, .cons code items =>
    (pack d.params input,code.code.needs cs h input) :: rows cs h input items

theorem row_necessary {ds : Module} {items : Collection m ds}
    {i : Nat} {h : Heap} {r : Val} {input : InputsByName} {args extra : List Val} {need : Prop}
    (hit : Module.entryAt (rows cs h input items) i = some (args,need))
    (valid : ∀ fn, Module.entryAt ds i = some fn → Satisfies m cs fn c)
    (pre : c.pre h r (args ++ extra)) : need := by
  induction items generalizing i with
  | nil => cases hit
  | cons p _ ih =>
    cases i with
    | zero =>
      cases hit
      exact (necessary (valid _ rfl) p pre).1
    | succ i => exact ih hit valid

theorem reached {src : String} {i : Nat} {h : Heap} {r : Val} {input : InputsByName}
    {args extra : List Val} {need : Prop}
    (ok : accepts n m = true)
    (hit : Module.entryAt (rows cs h input (collection ok)) i = some (args,need))
    (listed : contractAt cs (i+1) = some c)
    (pre : c.pre h r (args ++ extra))
    (file : ModuleResult src m cs) : need :=
  row_necessary hit (fun _ found => file.satisfies (id := i+1) found listed) pre

theorem unary {name : String} {domain : Int → Prop} {witness : Int} {answer : Int → Reply}
    (named : name = fn.name) (params : fn.params = [x]) (live : domain witness)
    (calls : ∀ heap i, domain i → p.code.needs cs heap (fun _ => i))
    (equation : ∀ i, domain i → Exponent.result (p.code.compute (fun _ => i)) = answer i) :
    Claim cs p (single name big domain answer) := by
  refine ⟨named,single_live (x := witness) trivial live,?_⟩
  rintro h r _ ⟨i,rfl,within⟩
  refine ⟨fun _ => i,[],by rw [params]; rfl,calls h i within,rfl,?_⟩
  intro j same _
  cases same
  exact equation i within

theorem binary {name : String} {domain : Int → Int → Prop} {a b : Int}
    {answer : Int → Int → Reply} (named : name = fn.name) (params : fn.params = [x,y])
    (unique : y ≠ x) (live : domain a b)
    (calls : ∀ heap i j, domain i j → p.code.needs cs heap (pair x i j))
    (equation : ∀ i j, domain i j → Exponent.result (p.code.compute (pair x i j)) = answer i j) :
    Claim cs p (two name domain answer) := by
  refine ⟨named,Contract.witness (args := [big a,big b]) ?_ ⟨a,b,rfl,live⟩,?_⟩
  · intro v present
    rcases List.mem_cons.mp present with rfl | tail
    · trivial
    · cases List.mem_singleton.mp tail
      trivial
  · rintro h r _ ⟨i,j,rfl,within⟩
    refine ⟨pair x i j,[],?_,calls h i j within,rfl,?_⟩
    · have same : (x == x) = true := @decide_eq_true _ (String.decEq x x) rfl
      have diff : (y == x) = false := @decide_eq_false _ (String.decEq y x) unique
      rw [params]
      change _ = [big (pair x i j x),big (pair x i j y)]
      dsimp only [pair]
      rw [same,diff]
      rfl
    · intro u v same _
      cases same
      exact equation i j within

end JsProof.JSCert.FlowBridge.Obligations
