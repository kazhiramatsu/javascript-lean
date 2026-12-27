import Test262SearchEffectsLaws

/-! Whole-file judgments. Every argument, assignment and assertion has
a derivation, including both sides of comparisons and the throw path. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects Values

def Computes (h : Realm) (expr : Expr) (v : V) (t : Realm) : Prop :=
  match expr with
  | .input input => input.eval h = some (v,t)
  | .search c => Invoked h c (.normal v,t)

theorem expr_iff (h : Realm) (e : Expr) (v : V) (t : Realm) :
    e.eval h = some (v,t) ↔ Computes h e v t := by
  cases e with
  | input => rfl
  | search c =>
    change _ ↔ Invoked h c _
    rw [← call_iff,Expr.eval]
    cases eval : c.eval h with
    | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
    | some pair =>
      obtain ⟨result,final⟩ := pair
      cases result with
      | normal => exact ⟨fun ok => (by cases ok; rfl),fun ok => (by cases ok; rfl)⟩
      | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

def Performs (h : Realm) (s : Statement) (final : Realm) : Prop :=
  match s with
  | .bind fresh id e =>
    (fresh || (lookup h id).isSome) = true ∧
    ∃ v t, Computes h e v t ∧ bindName t id v = final
  | .write base key expr =>
    ∃ i next k v t, evalTerm h base = some (.object i,next) ∧ key.eval (project next) = some k ∧
      Computes next expr v t ∧ write t i k v = some final
  | .same neg a b =>
    ∃ x y next, Computes h a x next ∧ Computes next b y final ∧
      (if neg then x ≠ y else x = y)
  | .truth e => Computes h e (.primitive (.flag true)) final
  | .skip c => ∃ x, Invoked h c (.normal x,final)
  | .throws expected c =>
    ∃ result, Invoked h c (result,final) ∧ matchesError final expected result = true
  | other => step h other = some final

theorem step_iff (h : Realm) (s : Statement) (final : Realm) :
    step h s = some final ↔ Performs h s final := by
  cases s with
  | uninitialized | setPrototype | define | setMethod => rfl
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
      | normal x => cases ok; exact ⟨x,(call_iff _ _ _).mp hit⟩
      | _ => cases ok
    · rintro ⟨x,ok⟩
      rw [(call_iff _ _ _).mpr ok]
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
        exact ⟨x,y,next,(expr_iff _ _ _ _).mp left,(expr_iff _ _ _ _).mp right,
          (ArrayScripts.same_iff _ _ _).mp yes⟩
      · cases test
    · rintro ⟨x,y,next,left,right,same⟩
      refine Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _).mpr left,
        Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _).mpr right,?_⟩⟩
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
        exact ⟨rfl,v,t,(expr_iff _ _ _ _).mp ev,Option.some.inj last⟩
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
        exact ⟨i,next,k,v,t,base,key,(expr_iff _ _ _ _).mp eval,wrote⟩
      | _ => cases rest
    · rintro ⟨i,next,k,v,t,base,key,eval,wrote⟩
      exact Assign.bind_some_iff.mpr ⟨_,base,Assign.bind_some_iff.mpr ⟨_,key,
        Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _).mpr eval,wrote⟩⟩⟩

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

def Completes (ss : List Statement) : Prop :=
  ss.any usesEffects = true ∧ ss.any usesSearch = true ∧ ss.any asserts = true ∧ ∃ final, Sequence initial ss final

theorem completes_iff (ss : List Statement) : check ss = true ↔ Completes ss := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hooks,call⟩,test⟩,ok⟩
    cases result : execute initial ss with
    | none => rw [result] at ok; cases ok
    | some after => exact ⟨hooks,call,test,_,(execute_iff _ _ _).mp result⟩
  · rintro ⟨hooks,call,test,after,steps⟩
    rw [(execute_iff _ _ _).mpr steps]
    exact ⟨⟨⟨hooks,call⟩,test⟩,rfl⟩

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strictMode effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes ss

theorem pass {src header body : String} {ts : Lex.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strictMode,parsed,nonempty,(completes_iff ss).mp ok⟩

end JsProof.Test262.SearchEffects
