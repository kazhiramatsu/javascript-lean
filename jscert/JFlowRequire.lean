import JFlowAnalyze

/-!
User contracts for a source-derived report. Each proof obligation
contains only a name, a live domain and an arithmetic postcondition.
No implementation AST, test trace or execution witness is supplied.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Require
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Certificate Arguments Integers Analyze

variable {src : String} {n : Nat} {entries : Report} {m : Module} {cs : Contracts}
  {e : Analyze.Entry} {c : Flow.Contract} {x y : String}

/-- The user may require a smaller domain or any relation on the
arguments, receiver, return value and final heap. -/
structure Claim (m : Module) (e : Analyze.Entry) (c : Flow.Contract) : Prop where
  named : c.name = e.fn.name
  live : c.live m
  answer : ∀ heap r args, c.pre heap r args →
    ∃ input more, args = pack e.fn.params input ++ more ∧
      c.post heap r args (Exponent.result (value input e.formula)) heap

theorem Claim.proof (goal : Claim m e c) (compiled : function n e.fn = some e.formula)
    (valid : admitted e.fn e.formula = true) : Proof n m e.fn c := by
  refine ⟨goal.named,goal.live,_,compiled,?_⟩
  intro heap r args pre
  obtain ⟨input,more,rfl,post⟩ := goal.answer heap r args pre
  obtain ⟨ready,hit⟩ := certify (m := m) valid heap r input more
  exact ⟨ready,_,hit,post⟩

inductive All (m : Module) : Report → Contracts → Prop where
  | nil : All m [] []
  | cons {d : Analyze.Entry} {spec : Flow.Contract} {ds : Report} {rest : Contracts} :
      Claim m d spec → All m ds rest → All m (d::ds) (spec::rest)

theorem aligned (goals : All m entries cs) (complete : Complete n entries) :
    Aligned n m (program entries) cs := by
  induction goals with
  | nil => exact .nil
  | cons first _ rest =>
    cases complete with
    | cons read valid others => exact .cons (first.proof read valid) (rest others)

theorem checked (compiled : analyze n src = some entries) (goals : All (program entries) entries cs) :
    ModuleResult src (program entries) cs := by
  have ok := Analyze.sound compiled
  have cert : File src n (program entries) cs :=
    ⟨ok.binding,ok.nonempty,ok.distinct,aligned goals ok.complete⟩
  exact cert.checked

theorem unary {name : String} {domain : Int → Prop} {witness : Int} {answer : Int → Reply}
    (named : name = e.fn.name) (params : e.fn.params = [x]) (live : domain witness)
    (equation : ∀ i, domain i → Exponent.result (value (fun _ => i) e.formula) = answer i) :
    Claim m e (single name big domain answer) := by
  refine ⟨named,single_live (x := witness) trivial live,?_⟩
  rintro h r _ ⟨i,rfl,within⟩
  refine ⟨fun _ => i,[],by rw [params]; rfl,rfl,?_⟩
  intro j same _
  cases same
  exact equation i within

def two (name : String) (domain : Int → Int → Prop) (answer : Int → Int → Reply) : Flow.Contract where
  name := name
  pre := fun _ _ args => ∃ i j, args = [big i,big j] ∧ domain i j
  post := fun h _ args out last => last = h ∧
    ∀ i j, args = [big i,big j] → domain i j → out = answer i j

def pair (first : String) (i j : Int) : InputsByName :=
  fun key => if key == first then i else j

theorem binary {name : String} {domain : Int → Int → Prop} {a b : Int}
    {answer : Int → Int → Reply} (named : name = e.fn.name) (params : e.fn.params = [x,y])
    (unique : y ≠ x) (live : domain a b)
    (equation : ∀ i j, domain i j → Exponent.result (value (pair x i j) e.formula) = answer i j) :
    Claim m e (two name domain answer) := by
  refine ⟨named,Contract.witness (args := [big a,big b]) ?_ ⟨a,b,rfl,live⟩,?_⟩
  · intro v present
    rcases List.mem_cons.mp present with rfl | tail
    · trivial
    · cases List.mem_singleton.mp tail
      trivial
  · rintro h r _ ⟨i,j,rfl,within⟩
    refine ⟨pair x i j,[],?_,rfl,?_⟩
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


variable {i : Nat} {r : Val} {s : World} {f : InputsByName} {more : List Val}

theorem selected {A B : Type} {xs : List A} {x : A} (translate : A → B)
    (member : Module.entryAt xs i = some x) :
    Module.entryAt (xs.map translate) i = some (translate x) := by
  induction xs generalizing i with
  | nil => cases member
  | cons first tail ih =>
    cases i with
    | zero => cases member; rfl
    | succ => exact ih member

theorem resolved {d : Flow.Decl} {j : Nat} {source : String}
    (file : ModuleResult source m cs) (found : Module.functionAt m j = some d)
    (hit : contractAt cs j = some c) {args : List Val} (pre : c.pre s.heap r args) :
    CorrectCall m cs j s r args c := by
  obtain ⟨other,eq,_,_,call⟩ := file.all _ _ found
  cases Option.some.inj (eq.symm.trans hit)
  exact call s r args pre

/-- A single concrete input can refute a proposed specification, including
one proved by a different verifier, when both use the same call semantics. -/
theorem necessary (compiled : analyze n src = some entries)
    (member : Module.entryAt entries i = some e)
    (listed : contractAt cs (i+1) = some c)
    (pre : c.pre s.heap r (pack e.fn.params f ++ more)) (spec : ModuleResult src m cs) :
    c.post s.heap r (pack e.fn.params f ++ more)
      (Exponent.result (value f e.formula)) s.heap := by
  have exactFile := Analyze.checked compiled
  have equal := spec.binding.symm.trans exactFile.binding
  cases equal
  have found : Module.functionAt (program entries) (i+1) = some e.fn :=
    selected Analyze.Entry.fn member
  have generated : contractAt (specs entries) (i+1) = some (contract e.fn e.formula) :=
    selected (fun z : Analyze.Entry => contract z.fn z.formula) member
  have observed := resolved (s := s) (r := r) (args := pack e.fn.params f ++ more)
    exactFile found generated ⟨f,more,rfl⟩
  have requested := resolved spec found listed pre
  obtain ⟨out,last,ok,only⟩ := observed.unique
  have post := (requested.allRuns out last ((only out last).mpr ⟨rfl,rfl⟩)).1
  rw [ok.1.2 f more rfl,ok.1.1] at post
  exact post

end JsProof.JSCert.FlowBridge.Require
