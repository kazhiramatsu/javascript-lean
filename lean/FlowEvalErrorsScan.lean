import FlowDescriptorsExpr
import Test262EvalErrors

/-!
Decode the complete nested string and stop at the first forbidden
rule. A verifier failure to parse the string gives no exception trace.
The syntax error branch in JsInterpreter.v 1966–1994 and JsPrettyRules.v
3282–3316 motivates the separation from declaration execution. This
fragment requires explicit evidence of an early error. No result from
the admitted run_eval_correct proof is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalErrorsComposition
open Objects DescriptorScripts
open EvalErrors (Rule Facts)
open Descriptors (Code Computation expansion)
open Flow (Runs)
variable {sys : Descriptors.Runtime} {h t u : Store} {strict helper : Bool}
  {p : EvalErrors.Program} {q : Rule} {qs : Facts}
  {proto : ObjectId} {result : Objects.Completion V} {src : String}



def fetch {A B : Type} (x : Option A) (k : A → Code B) : Code B :=
  match x with
  | some a => k a
  | none => .blocked "unsupported eval argument"

theorem fetch_iff {A B : Type} {x : Option A} {k : A → Code B} {b : B} :
    Runs sys (fetch x k) h b t ↔ ∃ a, x = some a ∧ Runs sys (k a) h b t := by
  cases x with
  | none => exact ⟨fun h => (by cases h),fun ⟨_,eq,_⟩ => nomatch eq⟩
  | some a =>
    exact ⟨fun h => ⟨a,rfl,h⟩,fun ⟨_,eq,h⟩ => by cases eq;exact h⟩

def first (strict : Bool) : Facts → Code Rule
  | [] => .blocked "no early error"
  | q :: qs => (.done (q.allowed strict) : Code Bool).bind fun allowed =>
    if allowed then first strict qs else .done q

theorem first_iff :
    Runs sys (first strict qs) h q t ↔ EvalErrors.first strict qs = some q ∧ h = t := by
  induction qs with
  | nil => exact ⟨fun h => (by cases h),fun h => nomatch h.1⟩
  | cons a tail ih =>
    rw [first,Runs.bind_iff,EvalErrors.first]
    constructor
    · rintro ⟨ok,mid,b,test⟩
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp b
      cases ans : Rule.allowed strict a <;> rw [ans] at test
      · obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp test
        exact ⟨rfl,rfl⟩
      · exact ih.mp test
    · intro eq
      refine ⟨_,_,Runs.done_iff.mpr ⟨rfl,rfl⟩,?_⟩
      cases ans : Rule.allowed strict a <;> rw [ans] at eq
      · have val : a = q := Option.some.inj eq.1
        exact Runs.done_iff.mpr ⟨val,eq.2⟩
      · exact ih.mpr eq

theorem permitted_prefix (run : Runs sys (first strict qs) h q t) :
    ∃ before after, qs = before ++ q :: after ∧
      (∀ a ∈ before, Rule.allowed strict a = true) ∧ ¬ Rule.Permitted strict q := by
  have e := (first_iff.mp run).1
  have bad := (EvalErrors.first_bad e).2
  clear run
  induction qs with
  | nil => cases e
  | cons a tail ih =>
    rw [EvalErrors.first] at e
    cases ok : Rule.allowed strict a with
    | false =>
      rw [ok] at e
      cases e
      exact ⟨[],tail,rfl,fun _ h => (nomatch h),bad⟩
    | true =>
      rw [ok] at e
      obtain ⟨xs,ys,eq,good,_⟩ := ih e
      refine ⟨a::xs,ys,congrArg (List.cons a) eq,?_,bad⟩
      intro item mem
      cases mem
      · exact ok
      · exact good item (by assumption)

def select (p : EvalErrors.Program) (strict : Bool) : Code Rule :=
  fetch (EvalErrors.Inner.scan p) fun xs =>
    fetch (EvalErrors.Inner.decode xs) fun parts =>
      first (p.caller strict || parts.1) parts.2

theorem select_iff :
    Runs sys (select p strict) h q t ↔ EvalErrors.Inner.reason p strict = some q ∧ h = t := by
  rw [select,fetch_iff,EvalErrors.Inner.reason]
  dsimp only [Bind.bind]
  rw [Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨xs,tokenized,decoded⟩
    obtain ⟨⟨m,fs⟩,read,later⟩ := fetch_iff.mp decoded
    obtain ⟨bad,same⟩ := first_iff.mp later
    exact ⟨⟨_,tokenized,Objects.Assign.bind_some_iff.mpr ⟨_,read,bad⟩⟩,same⟩
  · rintro ⟨⟨xs,tokenized,decoded⟩,same⟩
    obtain ⟨⟨m,fs⟩,read,bad⟩ := Objects.Assign.bind_some_iff.mp decoded
    exact ⟨_,tokenized,fetch_iff.mpr ⟨_,read,first_iff.mpr ⟨bad,same⟩⟩⟩

end JsProof.Test262.EvalErrorsComposition
