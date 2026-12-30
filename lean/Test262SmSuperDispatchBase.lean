import Test262SmSuperDispatchChange

/-!
Run the selected ordinary base with the actual newTarget, allocate from its prototype, then optionally write the base property by [[Set]]. A successful result requires the actual side effect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

def body : Option Nat → FunctionNew.Base.Body Unit
  | none => FunctionNew.noop
  | some n => fun i h => do
    let some (.normal true,t) := Objects.set deny h i (key "base") (num n) (.object i) h.nodes.length
      | none
    pure (.normal .undef,t)

def BodyEffect (value : Option Nat) (i : Nat) (h t : Store) : Prop :=
  match value with
  | none => t = h
  | some n => Objects.Set deny h i (key "base") (num n) (.object i) h.nodes.length (.normal true,t)

theorem body_iff {n i h out} :
    body n i h = some out ↔ ∃ t, BodyEffect n i h t ∧ out = (.normal .undef,t) := by
  cases n with
  | none =>
    constructor
    · intro ok;cases ok;exact ⟨_,rfl,rfl⟩
    · rintro ⟨t,same,done⟩
      change t = h at same
      cases same;cases done;rfl
  | some n =>
    constructor
    · intro ok
      rw [body] at ok
      dsimp only at ok
      cases hit : Objects.set deny h i (key "base") (num n) (.object i) h.nodes.length with
      | none => rw [hit] at ok;cases ok
      | some r =>
        rw [hit] at ok
        cases r with
        | mk c t =>
          cases c with
          | normal b => cases b <;> cases ok;exact ⟨_,Objects.set_iff.mpr hit,rfl⟩
          | _ => cases ok
    · rintro ⟨t,write,rfl⟩
      rw [body]
      dsimp only
      rw [Objects.set_iff.mp write]
      rfl

def baseBuild (s : RealmState) : Build := fun h f _ newTarget => do
  let n ← Classes.lookup f s.baseCode
  let some (.normal (.object i),t) :=
    FunctionNew.Base.construct deny (body n) 0 newTarget h.nodes.length h | none
  pure (i,t)

def Built (s : RealmState) (h : Store) (f newTarget i : Nat) (t : Store) : Prop :=
  ∃ n, Classes.lookup f s.baseCode = some n ∧
    FunctionNew.Base.Constructed deny (body n) 0 newTarget h.nodes.length h (.normal (.object i),t)

theorem built_iff {s h f args n i t} :
    baseBuild s h f args n = some (i,t) ↔ Built s h f n i t := by
  constructor
  · intro ok
    obtain ⟨value,code,done⟩ := unpack ok
    refine ⟨value,code,FunctionNew.Base.construct_iff.mp ?_⟩
    cases ran : FunctionNew.Base.construct deny (body value) 0 n h.nodes.length h with
    | none => rw [ran] at done;cases done
    | some out =>
      rw [ran] at done
      cases out with
      | mk c u =>
        cases c with
        | normal v => cases v <;> cases done;rfl
        | _ => cases done
  · rintro ⟨_,code,ran⟩
    refine repack code ?_
    rw [FunctionNew.Base.construct_iff.mpr ran]
    rfl

theorem Built.effects {s h f n i t} (b : Built s h f n i t) :
    ∃ value proto u fresh,
      Classes.lookup f s.baseCode = some value ∧
      Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,u) ∧
      u.allocate (FunctionNew.Base.fresh 0 proto) = (i,fresh) ∧
      u.node i = none ∧ fresh.node i = some (FunctionNew.Base.fresh 0 proto) ∧
      BodyEffect value i fresh t := by
  obtain ⟨value,code,ran⟩ := b
  have extract : ∀ out, FunctionNew.Base.Constructed deny (body value) 0 n h.nodes.length h out →
      out = (.normal (.object i),t) →
      ∃ proto u fresh,
        Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,u) ∧
        u.allocate (FunctionNew.Base.fresh 0 proto) = (i,fresh) ∧
        u.node i = none ∧ fresh.node i = some (FunctionNew.Base.fresh 0 proto) ∧
        BodyEffect value i fresh t := by
    intro out actual equal
    cases actual with
    | entered read allocated action =>
      obtain ⟨_,effect,rfl⟩ := body_iff.mp action
      cases equal
      have new := FunctionNew.Base.entered_at allocated
      exact ⟨_,_,_,read,allocated,new.1,new.2.1,effect⟩
    | _ => cases equal
  obtain ⟨_,_,_,read,alloc,new,hit,write⟩ := extract _ ran rfl
  exact ⟨_,_,_,_,code,read,alloc,new,hit,write⟩

def plan (s : RealmState) (i : Nat) : Plan :=
  ⟨i,classify s,baseBuild s⟩

theorem reached {s i form xs n self t}
    (ok : Invoked (plan s i) form xs n ⟨s.heap,none⟩ (.normal self,t)) :
    ∃ f, Resolves (plan s i) ⟨s.heap,none⟩ f true ∧
      Built s s.heap f n self t.heap ∧ t.bound = binding form self := by
  obtain ⟨f,found,ran,shape⟩ := receives ok
  exact ⟨f,found,(built_iff (args:=xs)).mp ran,shape⟩

end JsProof.Test262.SmSuperDispatch
