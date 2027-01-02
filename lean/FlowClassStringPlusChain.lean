import FlowClassStringPlusAdd
import FlowClassStringJoin
import Test262StringPlus

/-! Left-associative chains carry the previous sum and the current world. A prior result is read only where a term actually refers to it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPlus.AddFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V object)
open StringCalls.ArgumentFlow (methods models)
open Values (Text)

def term (old : Option Text) : Term → Code V
  | .prior => fetch old fun s => .done (.primitive (.text s))
  | .literal d => .done (.primitive d)
  | .ordinary => object (proto 0)

theorem term_effect (old x h) : effect (term old x) h = operand h old x := by
  cases x with
  | prior => cases old <;> rfl
  | _ => rfl

def chainPlan (old : Option Text) (s : Text) : List Term → Code Text
  | [] => .done s
  | x :: xs =>
    (term old x).bind fun v =>
    (Flow.TextAddition.plus methods StringCalls.ops s v).bind fun next =>
      chainPlan old next xs

theorem link_iff {old s xs h w t} :
    Runs machine (chainPlan old s xs) h w t ↔ Linked old h s xs w t := by
  induction xs generalizing h s with
  | nil =>
    exact ⟨fun ran => by cases ran; exact .done,fun ok => by cases ok; exact .done⟩
  | cons x xs ih =>
    rw [chainPlan,Flow.Linear.joined]
    constructor
    · rintro ⟨v,a,first,next⟩
      obtain ⟨u,b,sum,tail⟩ := Runs.bind_iff.mp next
      rw [term_effect] at first
      exact .more first ((Flow.TextAddition.plus_iff models).mp sum) (ih.mp tail)
    intro linked
    cases linked with
    | more read sum tail =>
      exact ⟨_,_,(term_effect ..).trans read,.bind
        ((Flow.TextAddition.plus_iff models).mpr sum) (ih.mpr tail)⟩

theorem eval_iff {old h s t} {e : Expr} :
    Runs machine (chainPlan old e.head e.rest) h s t ↔ eval h old e = some (s,t) := by
  rw [link_iff,eval]
  refine ⟨?_,linked⟩
  intro steps
  generalize e.head = head, e.rest = xs at *
  induction steps with
  | done => rfl
  | more got sum _ ih =>
    exact Assign.bind_some_iff.mpr ⟨_,got,Assign.bind_some_iff.mpr ⟨_,
      Strings.Plus.add_iff.mpr sum,ih⟩⟩

theorem append {old s xs ys h w t} :
    Runs machine (chainPlan old s (xs ++ ys)) h w t ↔
      ∃ mid u, Runs machine (chainPlan old s xs) h mid u ∧
        Runs machine (chainPlan old mid ys) u w t := by
  induction xs generalizing h s with
  | nil =>
    constructor
    · intro run; exact ⟨s,h,.done,run⟩
    rintro ⟨_,_,first,last⟩; cases first; exact last
  | cons x xs ih =>
    rw [List.cons_append,chainPlan,Runs.bind_iff]
    constructor
    · rintro ⟨v,a,read,rest⟩
      obtain ⟨r,b,joined,tail⟩ := Runs.bind_iff.mp rest
      obtain ⟨mid,u,before,after⟩ := ih.mp tail
      exact ⟨mid,u,.bind read (.bind joined before),after⟩
    rintro ⟨mid,u,before,after⟩
    obtain ⟨v,a,read,rest⟩ := Runs.bind_iff.mp before
    obtain ⟨r,b,joined,tail⟩ := Runs.bind_iff.mp rest
    exact ⟨v,a,read,.bind joined (ih.mpr ⟨mid,u,tail,after⟩)⟩

end JsProof.Test262.StringPlus.AddFlow
