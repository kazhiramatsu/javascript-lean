import Test262FrameExec

/-! Whole-file judgments. Every argument, assignment and assertion has
a derivation, including the order of both sides of SameValue comparisons. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FrameScripts
open Objects Values

def Computes (strict : Bool) (functions : Table) (h : Realm) (expr : Expr) (v : V) (t : Realm) : Prop :=
  match expr with
  | .input input => input.eval h = some (v,t)
  | .instanceOf value p => (Expr.instanceOf value p).eval strict functions h = some (v,t)
  | .call c => Invoked strict functions h c (.normal v,t)

theorem expr_iff (strict : Bool) (functions : Table) (h : Realm) (e : Expr) (v : V) (t : Realm) :
    e.eval strict functions h = some (v,t) ↔ Computes strict functions h e v t := by
  cases e with
  | input => rfl
  | instanceOf => rfl
  | call c =>
    change _ ↔ Invoked strict functions h c _
    rw [← call_iff,Expr.eval]
    cases eval : c.eval strict functions h with
    | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
    | some pair =>
      obtain ⟨result,final⟩ := pair
      cases result with
      | normal => exact ⟨fun ok => (by cases ok; rfl),fun ok => (by cases ok; rfl)⟩
      | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

def Performs (strict : Bool) (functions : Table) (h : Realm) (s : Statement) (final : Realm) : Prop :=
  match s with
  | .bind fresh id e =>
    (fresh || (lookup h id).isSome) = true ∧
    ∃ v t, Computes strict functions h e v t ∧ bindName t id v = final
  | .write base key expr =>
    ∃ i next k v t, base.eval h = some (.object i,next) ∧ key.eval (project next) = some k ∧
      Computes strict functions next expr v t ∧ write t i k v = some final
  | .same neg a b =>
    ∃ x y next, Computes strict functions h a x next ∧ Computes strict functions next b y final ∧
      (if neg then x ≠ y else x = y)
  | .truth e => Computes strict functions h e (.primitive (.flag true)) final
  | .skip c => ∃ x, Invoked strict functions h c (.normal x,final)
  | other => step strict functions h other = some final

theorem step_iff (strict : Bool) (functions : Table) (h : Realm) (s : Statement) (final : Realm) :
    step strict functions h s = some final ↔ Performs strict functions h s final := by
  cases s with
  | declaration | uninitialized | constructor => rfl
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
      obtain ⟨⟨result,t⟩,hit,ok⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | normal x => cases ok; exact ⟨x,call_iff.mp hit⟩
      | _ => cases ok
    · rintro ⟨x,ok⟩
      rw [call_iff.mpr ok]
      rfl
  | same neg a b =>
    rw [step,Performs]
    constructor
    · intro ok
      obtain ⟨⟨x,next⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨y,after⟩,right,test⟩ := Assign.bind_some_iff.mp rest
      dsimp only at test
      split at test
      · next yes =>
        cases test
        exact ⟨x,y,next,(expr_iff _ _ _ _ _ _).mp left,(expr_iff _ _ _ _ _ _).mp right,
          (ArrayScripts.same_iff _ _ _).mp yes⟩
      · cases test
    · rintro ⟨x,y,next,left,right,same⟩
      refine Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _ _ _).mpr left,
        Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _ _ _).mpr right,?_⟩⟩
      exact ite_eq_left ((ArrayScripts.same_iff _ _ _).mpr same)
  | bind fresh id expr =>
    rw [step,Performs]
    cases ok : fresh || (lookup h id).isSome with
    | false => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
    | true =>
      constructor
      · intro step
        obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp step
        obtain ⟨⟨v,t⟩,ev,last⟩ := Assign.bind_some_iff.mp rest
        exact ⟨rfl,v,t,(expr_iff _ _ _ _ _ _).mp ev,Option.some.inj last⟩
      · rintro ⟨_,v,t,ev,rfl⟩
        rw [← expr_iff] at ev
        rw [ev]
        rfl
  | write receiver property expr =>
    rw [step,Performs]
    constructor
    · intro ok
      obtain ⟨⟨r,next⟩,base,rest⟩ := Assign.bind_some_iff.mp ok
      cases r with
      | object i =>
        obtain ⟨k,key,tail⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨⟨v,t⟩,eval,wrote⟩ := Assign.bind_some_iff.mp tail
        exact ⟨i,next,k,v,t,base,key,(expr_iff _ _ _ _ _ _).mp eval,wrote⟩
      | _ => cases rest
    · rintro ⟨i,next,k,v,t,base,key,eval,wrote⟩
      exact Assign.bind_some_iff.mpr ⟨_,base,Assign.bind_some_iff.mpr ⟨_,key,
        Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _ _ _).mpr eval,wrote⟩⟩⟩

inductive Sequence (strict : Bool) (functions : Table) : Realm → List Statement → Realm → Prop where
  | done : Sequence strict functions h [] h
  | next : Performs strict functions h s next → Sequence strict functions next tail final → Sequence strict functions h (s :: tail) final

theorem execute_iff (strict : Bool) (functions : Table) (h : Realm) (ss : List Statement) (after : Realm) :
    execute strict functions h ss = some after ↔ Sequence strict functions h ss after := by
  induction ss generalizing h with
  | nil => exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s tail ih =>
    rw [execute,Assign.bind_some_iff]
    constructor
    · rintro ⟨next,first,rest⟩
      exact .next ((step_iff _ _ _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {strict : Bool} {functions : Table} {h final₁ final₂ : Realm} {ss : List Statement}
    (left : Sequence strict functions h ss final₁) (right : Sequence strict functions h ss final₂) : final₁ = final₂ :=
  Option.some.inj (((execute_iff _ _ _ _ _).mpr left).symm.trans ((execute_iff _ _ _ _ _).mpr right))

def Completes (strict : Bool) (ss : List Statement) : Prop :=
  ss.any usesCallback = true ∧ ss.any asserts = true ∧
    ∃ functions start final, hoist ss = some (functions,start) ∧ Sequence strict functions start ss final

theorem inMode_iff (strict : Bool) (ss : List Statement) :
    inMode strict ss = true ↔ Completes strict ss := by
  simp only [inMode,admitted,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨call,test⟩,ok⟩
    cases result : run strict ss with
    | none => rw [result] at ok; cases ok
    | some after =>
      obtain ⟨⟨functions,start⟩,ready,done⟩ := Assign.bind_some_iff.mp result
      exact ⟨call,test,_,_,after,ready,(execute_iff _ _ _ _ _).mp done⟩
  · rintro ⟨call,test,functions,start,after,ready,steps⟩
    have done : run strict ss = some after :=
      Assign.bind_some_iff.mpr ⟨_,ready,(execute_iff _ _ _ _ _).mpr steps⟩
    rw [done]
    exact ⟨⟨call,test⟩,rfl⟩

theorem check_iff {ss : List Statement} :
    check ss = true ↔ ∀ strict, Completes strict ss := by
  rw [check,Bool.and_eq_true,inMode_iff,inMode_iff]
  exact ⟨fun pair strict => by cases strict; exact pair.1; exact pair.2,
    fun all => ⟨all false,all true⟩⟩

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (FrameScan.lexCut a b) strictMode effective ts ∧
    parse ts = some ss ∧ ss ≠ [] ∧ Completes strictMode ss

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : FrameScan.lexCut a b body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨a,b,ts,ss,lexedWith _ bind comment tokens strictMode,parsed,nonempty,check_iff.mp ok strictMode⟩

end JsProof.Test262.FrameScripts
