import Test262ArgumentBagTagBuild

/-!
Record the actual receiver and tag only when the getter runs. Its
fresh empty object becomes the descriptor for the destination.
The script compares a literal string to the tag on each call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ArgumentBagTag
open Values Objects
open Objects.Properties (defineProperty defineProperties DefinesMany)
open EnumerateOwnFlag (fresh)

structure Program where
  name : Text
  expected : Text
  deriving Repr, Lean.ToExpr

def Program.prop (p : Program) := Key.string p.name
def Program.tag (p : Program) := Objects.Value.primitive (.text p.expected)

def getter (h : Memory) (self : V) : Outcome Events V :=
  match invoke h self with
  | some (.normal tag,t) =>
    let (i,z) := t.allocate fresh
    (.normal (.object i),{z with extra := (self,tag)::t.extra})
  | _ => (.typeError,h)

def hooks : Objects.Properties.Hooks Events :=
  ⟨fun i self args h => if i == 9 && args.isEmpty then getter h self else (.typeError,h),
    fun _ i => i == 9⟩

def observe (p : Program) (strict : Bool) : Option Bool := do
  let (.normal a,h) ← defineProperty .object hooks (after strict) 4 (.object 12)
    p.prop (.object 10) | none
  guard (decide (a = .object 12))
  let (.normal b,t) ← defineProperties hooks h 4 1 12 | none
  let o ← t.node 1
  return decide (b = .object 1) &&
    decide (invoke h (.object 12) = some (.normal p.tag,h)) &&
    decide (t.extra = [(.object 12,p.tag)]) &&
    decide (o.own p.prop = some (.data (.primitive .undef) false false false))

def check (p : Program) :=
  decide (observe p false = some true) && decide (observe p true = some true)

def Verified (p : Program) : Prop :=
  ∀ strict, ∃ h t o,
    CallSequence.Constructed (constructors strict) begin fetch [] (.normal 12,after strict) ∧
    defineProperty .object hooks (after strict) 4 (.object 12) p.prop (.object 10) =
      some (.normal (.object 12),h) ∧
    TagRead h (.object 12) p.tag h ∧
    DefinesMany hooks h 4 1 12 (.normal (.object 1),t) ∧
    t.extra = [(.object 12,p.tag)] ∧ t.node 1 = some o ∧
    o.own p.prop = some (.data (.primitive .undef) false false false)

theorem verified {p} (ok : check p = true) : Verified p := by
  intro strict
  obtain ⟨sloppy,firm⟩ := Bool.and_eq_true_iff.mp ok
  have result : observe p strict = some true := by
    cases strict
    · exact of_decide_eq_true sloppy
    · exact of_decide_eq_true firm
  unfold observe at result
  obtain ⟨⟨a,h⟩,installed,step⟩ := Assign.bind_some_iff.mp result
  cases a with
  | normal x =>
    obtain ⟨first,step⟩ := DescriptorScripts.guard_then.mp step
    obtain ⟨⟨b,t⟩,defined,step⟩ := Assign.bind_some_iff.mp step
    cases b with
    | normal y =>
      obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp step
      obtain ⟨tests,own⟩ := Bool.and_eq_true_iff.mp (Option.some.inj done)
      obtain ⟨tests,events⟩ := Bool.and_eq_true_iff.mp tests
      obtain ⟨second,read⟩ := Bool.and_eq_true_iff.mp tests
      rw [of_decide_eq_true first] at installed
      rw [of_decide_eq_true second] at defined
      exact ⟨h,t,o,(built strict).1,installed,invoked (of_decide_eq_true read),
        Objects.Properties.defineProperties_iff.mp defined,of_decide_eq_true events,node,
        of_decide_eq_true own⟩
    | _ => cases step
  | _ => cases step

end JsProof.Test262.ArgumentBagTag
