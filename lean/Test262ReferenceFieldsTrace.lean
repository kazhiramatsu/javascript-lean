import Test262ReferenceFieldsProgram

/-!
The operational trace exposes a cut before any chosen suffix while retaining the full Script's declaration instantiation. The same complete input has unique heap and completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceFields
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)

inductive Step (strict : Bool) (s : State) : Command → State → Prop where
  | funDecl : Step strict s (.functionDecl d) s
  | varDecl : Objects.Assignment.Executes
      (ReferenceDelete.actions strict x (rhs.right strict)) s.2 (.normal v,t) →
      Step strict s (.variableDecl x rhs) (s.1,t)
  | member : location strict s.2 base = some (i,u) → CheckedSet u i k.key v t →
      Step strict s (.member base k v) (some v,t)
  | test : passes strict s.2 comparison = some t → Step strict s (.test comparison) (some .undef,t)
  | call : ReferenceFields.call strict s.2 x = some t →
      Step strict s (.call x) (some .undef,t)

inductive Steps (strict : Bool) : Program → State → State → Prop where
  | nil : Steps strict [] s s
  | cons : Step strict s x u → Steps strict xs u t → Steps strict (x::xs) s t

theorem step_iff : step strict s x = some t ↔ Step strict s x t := by
  constructor
  · intro ok
    cases x with
    | functionDecl => cases ok; exact .funDecl
    | variableDecl =>
      obtain ⟨_,decl,ok⟩ := unpack ok
      obtain ⟨_,ex⟩ := ReferenceDelete.inserted.mp decl
      cases ok
      exact .varDecl ex
    | member =>
      obtain ⟨⟨_,_⟩,known,ok⟩ := unpack ok
      obtain ⟨_,wrote,ok⟩ := unpack ok
      cases ok
      exact .member known (write_iff.mp wrote)
    | test =>
      obtain ⟨_,pass,ok⟩ := unpack ok
      cases ok
      exact .test pass
    | call =>
      obtain ⟨_,ran,ok⟩ := unpack ok
      cases ok
      exact .call ran
  · intro rule
    cases rule with
    | funDecl => rfl
    | varDecl ex => exact repack (ReferenceDelete.inserted.mpr ⟨_,ex⟩) rfl
    | member loc wrote => exact repack loc (repack (write_iff.mpr wrote) rfl)
    | test pass | call pass => exact repack pass rfl

theorem steps_iff : steps strict p s = some t ↔ Steps strict p s t := by
  induction p generalizing s with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ok; cases ok; rfl
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .cons (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | cons first rest => exact repack (step_iff.mpr first) (ih.mpr rest)

def Ran (strict : Bool) (p : Program) (v : V) (t : World) :=
  ∃ h slot, initial p = some h ∧ Steps strict p (StaticArrow.directive strict,h) (slot,t) ∧
    slot.getD .undef = v

theorem run_iff : run strict p = some (v,t) ↔ Ran strict p v t := by
  constructor
  · intro ok
    obtain ⟨_,init,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,path,ok⟩ := unpack ok
    cases ok
    exact ⟨_,_,init,steps_iff.mp path,rfl⟩
  · rintro ⟨_,_,init,path,rfl⟩
    exact repack init (repack (steps_iff.mpr path) rfl)

theorem Ran.unique (a : Ran strict p v t) (b : Ran strict p w u) : v = w ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b)))

theorem Ran.at_cut (a : Ran strict (xs ++ ys) v t) :
    ∃ h u slot, initial (xs ++ ys) = some h ∧
      Steps strict xs (StaticArrow.directive strict,h) u ∧
      Steps strict ys u (slot,t) ∧ slot.getD .undef = v := by
  obtain ⟨h,slot,ready,path,answer⟩ := a
  have cut : ∀ {s}, Steps strict (xs ++ ys) s (slot,t) →
      ∃ u, Steps strict xs s u ∧ Steps strict ys u (slot,t) := by
    clear ready path
    induction xs with
    | nil => exact fun {s} rest => ⟨s,.nil,rest⟩
    | cons x xs ih =>
      intro s all
      cases all with
      | cons first rest =>
        obtain ⟨u,left,right⟩ := ih rest
        exact ⟨u,.cons first left,right⟩
  obtain ⟨u,left,right⟩ := cut path
  exact ⟨_,_,_,ready,left,right,answer⟩

theorem check_iff : check p = true ↔ ∀ strict, ∃ v t, Ran strict p v t := by
  have one (strict) : (run strict p).isSome = true ↔ ∃ v t, Ran strict p v t := by
    constructor
    · intro ok
      cases eq : run strict p with
      | none => rw [eq] at ok; cases ok
      | some r => obtain ⟨v,t⟩ := r; exact ⟨v,t,run_iff.mp eq⟩
    · rintro ⟨_,_,ran⟩
      rw [run_iff.mpr ran]
      rfl
  rw [check,Bool.and_eq_true,one,one]
  constructor
  · rintro ⟨a,b⟩ strict; cases strict
    · exact a
    · exact b
  · exact fun h => ⟨h false,h true⟩

end JsProof.Test262.ReferenceFields
