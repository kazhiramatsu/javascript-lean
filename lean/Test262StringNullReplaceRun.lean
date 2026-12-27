import Test262StringNullHookInput

/-! Reuse the same ordinary object and callback across all assertions.
Each callback returns its string as-is. Only the template path performs
GetSubstitution. Both paths leave the projected heap unchanged. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringNullReplace
open Objects
open Values (Text)
open StringScripts (World)
open StringNullHook (heap ops callback text pattern)

structure Action where
  mode : Strings.Replacement.Mode
  subject : Text
  template : Option Text
  expected : Text
  deriving Repr, Lean.ToExpr

structure Program where
  query : Text
  replacement : Text
  actions : List Action
  deriving Repr, Lean.ToExpr

def argument : Option Text → Objects.Value
  | some t => text t
  | none => .object callback

def Action.request (a : Action) : Strings.Replacement.Request :=
  ⟨a.mode,text a.subject,pattern,argument a.template⟩

def library (q r : Text) := (ops q (some r)).strings
def base (r : Text) := heap .replace (some r)
def job (s q : Text) : Strings.Functional.Job := ⟨.object callback,s,q⟩

theorem fixedHeap {h u : World} {is : List Nat}
    (good : Strings.allowed r = true)
    (past : Strings.Functional.Prior (library q r) (job s q) h is u) : h = u := by
  induction past with
  | nil => rfl
  | @step start _ _ next _ _ applied _ ih =>
    obtain ⟨v,t,call,coerced⟩ := Strings.Functional.normal applied
    change some (Objects.Completion.normal (text r),start) = some (.normal v,t) at call
    cases call
    have eq := (Strings.MatchCreation.primitive good (library q r) start).symm.trans
      (Strings.coerce_iff.mpr coerced)
    cases eq
    exact ih

def Action.check (q r : Text) (a : Action) : Bool :=
  Strings.allowed a.subject &&
  match a.template with
  | some t => Strings.allowed t && decide (StringReplace.build a.mode a.subject q t = some a.expected)
  | none =>
    match Strings.Functional.run (library q r) a.mode (job a.subject q) (base r) with
    | some ⟨.normal w,_,_⟩ => decide (w = a.expected)
    | _ => false

def Action.Valid (q r : Text) (a : Action) :=
  StringReplace.Listed a.mode ∧
  ∃ indices, (∀ ed, Strings.Replacement.Dispatched ed (ops q (some r)) a.request (base r)
    ⟨.normal a.expected,base r,indices⟩) ∧
    (a.template = none → Strings.Replacement.Matches a.subject q a.mode 0 indices)

theorem selected {a : Action} (good : Strings.allowed r = true) (ok : a.check q r = true) :
    ∃ indices, Strings.Replacement.Selected (library q r) a.mode (argument a.template)
      a.subject q (base r) ⟨.normal a.expected,base r,indices⟩ ∧
      (a.template = none → Strings.Replacement.Matches a.subject q a.mode 0 indices) := by
  rw [Action.check,Bool.and_eq_true] at ok
  obtain ⟨_,done⟩ := ok
  cases chosen : a.template with
  | some t =>
    rw [chosen] at done
    obtain ⟨valid,hit⟩ := Bool.and_eq_true _ _ |>.mp done
    obtain ⟨steps,small⟩ := StringReplace.built (of_decide_eq_true hit)
    refine ⟨[],?_,by intro bad;cases bad⟩
    rw [Strings.Replacement.Selected,ite_eq_right (by exact Bool.false_ne_true)]
    exact .value (Strings.coerce_iff.mp (Strings.MatchCreation.primitive valid _ _))
      ⟨_,steps,small,rfl⟩
  | none =>
    rw [chosen] at done
    dsimp only at done
    split at done
    next w h indices found =>
      have eq : w = a.expected := of_decide_eq_true done
      subst w
      have ran := Strings.Functional.run_iff.mp found
      obtain ⟨sites,past,_⟩ := ran.complete rfl
      have eq : base r = h := fixedHeap good past
      subst h
      refine ⟨indices,?_,fun _ => sites⟩
      rw [Strings.Replacement.Selected,ite_eq_left (by rfl)]
      exact ran
    next => cases done

theorem action {a : Action} (small : Strings.allowed q = true)
    (good : Strings.allowed r = true) (ok : a.check q r = true) : a.Valid q r := by
  obtain ⟨indices,steps,sites⟩ := selected good ok
  rw [Action.check,Bool.and_eq_true] at ok
  refine ⟨StringReplace.listed _,indices,fun ed => ⟨base r,?_,?_⟩,sites⟩
  · cases a with
    | mk mode s t expected =>
      cases mode with
      | once => exact StringNullHook.absent .replace s q (some r) (argument t) ed
      | all => exact StringNullHook.absent .replaceAll s q (some r) (argument t) ed
  · exact .value (Strings.coerce_iff.mp (Strings.MatchCreation.primitive ok.1 _ _))
      (.value (StringNullHook.converted .replace (some r) small) steps)

def check (p : Program) :=
  Strings.allowed p.query && Strings.allowed p.replacement &&
  !p.actions.isEmpty && p.actions.all (Action.check p.query p.replacement)

def Verified (p : Program) :=
  StringNullHook.Installed .replace ∧ p.actions ≠ [] ∧
  ∀ a ∈ p.actions, a.Valid p.query p.replacement

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨StringNullHook.installed _,?_,fun a member => action ok.1.1.1 ok.1.1.2 (StringNullHook.each ok.2 a member)⟩
  intro bad
  rw [bad] at ok
  cases ok.1.2

end JsProof.Test262.StringNullReplace
