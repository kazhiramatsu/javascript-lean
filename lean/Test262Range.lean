import Test262RangeLaws

/-! Whole-file judgments. Every argument, assignment and assertion has
a derivation, including both sides of comparisons and the throw path. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RangeScripts
open Objects Values

def Computes (h : Realm) (expr : Expr) (v : V) (t : Realm) : Prop :=
  match expr with
  | .invoke c => Invoked h c (.normal v,t)
  | .instanceOf c kind =>
    ∃ result flag, Invoked h c (.normal result,t) ∧ kind.test t result = some flag ∧
      v = ArrayCallback.boolean flag
  | other => other.eval h = some (v,t)

theorem expr_iff (h : Realm) (e : Expr) (v : V) (t : Realm) :
    e.eval h = some (v,t) ↔ Computes h e v t := by
  cases e with
  | input | typeMethod | own | member | defined | frozen | arrayBrand => rfl
  | invoke => exact normal_iff _ _ _ _
  | instanceOf c kind =>
    rw [Expr.eval,Computes]
    constructor
    · intro ok
      obtain ⟨⟨result,u⟩,reply,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨flag,yes,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨result,flag,(normal_iff _ _ _ _).mp reply,yes,rfl⟩
    · rintro ⟨result,flag,reply,yes,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,(normal_iff _ _ _ _).mpr reply,
        Assign.bind_some_iff.mpr ⟨flag,yes,rfl⟩⟩

def Compared (h : Realm) (a b : Expr) (predicate : V → V → Bool) (after : Realm) : Prop :=
  ∃ x y next, Computes h a x next ∧ Computes next b y after ∧ predicate x y = true

theorem compare_iff (h : Realm) (a b : Expr) (predicate : V → V → Bool) (after : Realm) :
    compare h a b predicate = some after ↔ Compared h a b predicate after := by
  constructor
  · intro ok
    obtain ⟨⟨x,next⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨y,final⟩,right,test⟩ := Assign.bind_some_iff.mp rest
    dsimp only at test
    split at test
    · next yes =>
      cases test
      exact ⟨x,y,next,(expr_iff _ _ _ _).mp left,(expr_iff _ _ _ _).mp right,yes⟩
    · cases test
  · rintro ⟨x,y,next,left,right,same⟩
    refine Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _).mpr left,
      Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _).mpr right,?_⟩⟩
    exact ite_eq_left same

def Observed (h : Realm) (a b : Expr) (final : Realm) : Prop :=
  ∃ i j t u, Computes h a (.object i) t ∧ Computes t b (.object j) u ∧
    Compare.Compared u i j budget final

theorem observe_iff (h : Realm) (a b : Expr) (final : Realm) :
    observe h a b = some final ↔ Observed h a b final := by
  constructor
  · intro ok
    obtain ⟨⟨x,t⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
    cases x with
    | primitive | symbol => cases rest
    | object i =>
      obtain ⟨⟨y,u⟩,right,done⟩ := Assign.bind_some_iff.mp rest
      cases y with
      | primitive | symbol => cases done
      | object j => exact ⟨i,j,t,u,(expr_iff _ _ _ _).mp left,(expr_iff _ _ _ _).mp right,
          Compare.check_iff.mp done⟩
  · rintro ⟨i,j,t,u,left,right,done⟩
    exact Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _).mpr left,
      Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _).mpr right,Compare.check_iff.mpr done⟩⟩

def Performs (h : Realm) (s : Statement) (final : Realm) : Prop :=
  match s with
  | .setup stmt => CallbackScripts.Performs [] h stmt final
  | .bind fresh id e =>
    fresh.allowed h id = true ∧
    ∃ v t, Computes h e v t ∧ SearchEffects.bindName t id v = final
  | .same neg a b => Compared h a b (ArrayScripts.same neg) final
  | .matches a b => Observed h a b final
  | .strict a b => Compared h a b ArrayScripts.strict final
  | .truth e => Computes h e (.primitive (.flag true)) final
  | .skip c => ∃ x, Invoked h c (.normal x,final)
  | .throws expected c =>
    ∃ result, Invoked h c (result,final) ∧ SearchEffects.matchesError final expected result = true
  | other => step h other = some final

theorem step_iff (h : Realm) (s : Statement) (final : Realm) :
    step h s = some final ↔ Performs h s final := by
  cases s with
  | borrow | borrowObject | remove | install | write => rfl
  | «matches» => exact observe_iff _ _ _ _
  | setup => exact CallbackScripts.step_iff _ _ _ _
  | same | strict => exact compare_iff _ _ _ _ _
  | truth e =>
    rw [step,Performs,← expr_iff]
    constructor
    · intro ok
      obtain ⟨⟨v,t⟩,hit,ok⟩ := Assign.bind_some_iff.mp ok
      cases v with
      | primitive d =>
        cases d with
        | flag b =>
          cases b with
          | true => cases ok; exact hit
          | false => cases ok
        | _ => cases ok
      | _ => cases ok
    · intro hit
      rw [hit]
      rfl
  | skip c =>
    rw [step,Performs]
    constructor
    · intro ok
      obtain ⟨⟨x,t⟩,hit,rfl⟩ := Assign.map_some ok
      exact ⟨x,(normal_iff _ _ _ _).mp hit⟩
    · rintro ⟨x,ok⟩
      rw [(normal_iff _ _ _ _).mpr ok]
      rfl
  | throws e c =>
    rw [step,Performs]
    constructor
    · intro ok
      obtain ⟨⟨result,t⟩,hit,test⟩ := Assign.bind_some_iff.mp ok
      dsimp only at test
      split at test
      · next yes =>
        cases test
        exact ⟨result,(call_iff _ _ _).mp hit,yes⟩
      · cases test
    · rintro ⟨result,ran,yes⟩
      refine Assign.bind_some_iff.mpr ⟨_,(call_iff _ _ _).mpr ran,?_⟩
      exact ite_eq_left yes
  | bind fresh id expr =>
    rw [step,Performs]
    cases ok : fresh.allowed h id with
    | false => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
    | true =>
      constructor
      · intro step
        obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp step
        obtain ⟨⟨v,t⟩,ev,last⟩ := Assign.bind_some_iff.mp rest
        exact ⟨rfl,v,t,(expr_iff _ _ _ _).mp ev,Option.some.inj last⟩
      · rintro ⟨_,v,t,ev,rfl⟩
        rw [← expr_iff] at ev
        rw [ev]
        rfl

inductive Sequence : Realm → List Statement → Realm → Prop where
  | done : Sequence h [] h
  | next : Performs h s next → Sequence next tail final → Sequence h (s :: tail) final

theorem execute_iff (h : Realm) (ss : List Statement) (after : Realm) :
    execute h ss = some after ↔ Sequence h ss after := by
  induction ss generalizing h with
  | nil => exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s tail ih =>
    rw [execute,Assign.bind_some_iff]
    constructor
    · rintro ⟨next,first,rest⟩
      exact .next ((step_iff _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {h final₁ final₂ : Realm} {ss : List Statement}
    (left : Sequence h ss final₁) (right : Sequence h ss final₂) : final₁ = final₂ :=
  Option.some.inj (((execute_iff _ _ _).mpr left).symm.trans ((execute_iff _ _ _).mpr right))

def Completes (withCompare : Bool) (ss : List Statement) : Prop :=
  admitted withCompare ss = true ∧ ∃ final, Sequence initial ss final

theorem completes_iff {withCompare : Bool} (ss : List Statement) : check withCompare ss = true ↔ Completes withCompare ss := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨seen,ok⟩
    cases result : execute initial ss with
    | none => rw [result] at ok; cases ok
    | some after => exact ⟨seen,_,(execute_iff _ _ _).mp result⟩
  · rintro ⟨seen,after,steps⟩
    rw [(execute_iff _ _ _).mpr steps]
    exact ⟨seen,rfl⟩

def Pass (withCompare strictMode : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (ArrayScan.lexCut a b) strictMode effective ts ∧
    parse ts = some ss ∧ ss ≠ [] ∧ Completes withCompare ss

theorem pass_cut {withCompare : Bool} {src header body a b : String} {ts : Lex.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : ArrayScan.lexCut a b body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check withCompare ss = true) (strictMode : Bool) :
    Pass withCompare strictMode (script strictMode src) :=
  ⟨a,b,ts,ss,lexedWith (ArrayScan.lexCut a b) bind comment tokens strictMode,
    parsed,nonempty,(completes_iff ss).mp ok⟩

theorem pass {withCompare : Bool} {src header body : String} {ts : Lex.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check withCompare ss = true) (strictMode : Bool) :
    Pass withCompare strictMode (script strictMode src) :=
  pass_cut (a := (ArrayScan.chunks body).1) (b := (ArrayScan.chunks body).2)
    bind comment tokens parsed nonempty ok strictMode

end JsProof.Test262.RangeScripts
