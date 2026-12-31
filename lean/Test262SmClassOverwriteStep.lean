import Test262SmClassOverwriteCode

/-!
A constructor runs via the class's own identity. Then Get executes any surviving getter with the instance receiver. In call position the same instance is the receiver even for an ordinary function returned by a getter. An abrupt Get or Call cannot reach the final check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassOverwrite
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


def body (effect : Effect) : FunctionNew.Base.Body Memory := fun _ h => some (eval h effect)

def construct (h : World) (q : Action) : Option (Nat × World) := do
  let p := h.nodes.length
  guard (canConstruct q.definition.ctor)
  let t ← placeAll p (pair h q.name) q.definition.methods
  let (.normal (.object x),u) ← FunctionNew.Base.construct call (body q.definition.ctor) 0 (p+1) 1 t
    | none
  pure (x,u)

def Constructed (h : World) (q : Action) (x : Nat) (u : World) :=
  canConstruct q.definition.ctor = true ∧
  let p := h.nodes.length
  ∃ t, PlacedAll p (pair h q.name) q.definition.methods t ∧
    FunctionNew.Base.Constructed call (body q.definition.ctor) 0 (p+1) 1 t (.normal (.object x),u)

theorem construct_iff {h q x u} : construct h q = some (x,u) ↔ Constructed h q x u := by
  constructor
  · intro ok
    obtain ⟨_,gate,a⟩ := unpack ok
    obtain ⟨_,defined,b⟩ := unpack a
    obtain ⟨⟨c,_⟩,built,done⟩ := unpack b
    cases c with
    | normal v =>
      cases v <;> cases done
      exact ⟨guarded gate,_,placeAll_iff.mp defined,FunctionNew.Base.construct_iff.mp built⟩
    | _ => cases done
  · rintro ⟨gate,_,defined,built⟩
    exact repack (held gate) (repack (placeAll_iff.mpr defined)
      (repack (FunctionNew.Base.construct_iff.mpr built) rfl))

def sameResult (h : World) (n : Nat) :=
  h.extra.valid && HarnessSelf.equal (num h.extra.result) (num n)

def Matches (h : World) (n : Nat) := h.extra.valid = true ∧ num h.extra.result = num n

theorem sameResult_iff {h n} : sameResult h n = true ↔ Matches h n := by
  unfold sameResult Matches
  rw [Bool.and_eq_true,HarnessSelf.same_iff]

def before (h : World) (q : Action) :=
  h.extra.valid && q.explicit.all (sameResult h)

def target (q : Action) := key (if q.explicit.isSome then "constructor" else "method")

def apply (q : Action) (h : World) (x : Nat) (f : V) : Option World :=
  if q.call then
    match f with
    | .object i =>
      match call i (.object x) [] h with
      | (.normal _,u) => some u
      | _ => none
    | _ => none
  else some h

inductive Applied (q : Action) (h : World) (x : Nat) : V → World → Prop
  | read : q.call = false → Applied q h x v h
  | invoke : q.call = true → call f (.object x) [] h = (.normal v,u) → Applied q h x (.object f) u

theorem apply_iff {q h x v t} : apply q h x v = some t ↔ Applied q h x v t := by
  constructor
  · intro ok
    unfold apply at ok
    cases use : q.call with
    | false => rw [use] at ok;cases ok;exact .read use
    | true =>
      rw [use] at ok
      cases v with
      | object i =>
        cases invoked : call i (.object x) [] h with
        | mk c u =>
          dsimp only at ok
          rw [invoked] at ok
          cases c <;> cases ok
          exact .invoke use invoked
      | _ => cases ok
  · intro ok
    cases ok with
    | read no => unfold apply;rw [no];rfl
    | invoke yes done => rw [apply,yes,done];rfl

def step (h : World) (q : Action) : Option World := do
  let (x,u) ← construct h q
  guard (before u q)
  let (.normal v,t) ← Objects.get call u x (target q) (.object x) u.nodes.length | none
  guard t.extra.valid
  let z ← apply q t x v
  guard (sameResult z q.expected)
  pure z

def Step (h : World) (q : Action) (z : World) :=
  ∃ x u v t, Constructed h q x u ∧ before u q = true ∧
    Get call u x (target q) (.object x) u.nodes.length (.normal v,t) ∧
    t.extra.valid = true ∧ Applied q t x v z ∧ Matches z q.expected

theorem step_iff {h q z} : step h q = some z ↔ Step h q z := by
  constructor
  · intro ok
    obtain ⟨⟨x,u⟩,made,a⟩ := unpack ok
    obtain ⟨_,pre,b⟩ := unpack a
    obtain ⟨⟨c,t⟩,read,r⟩ := unpack b
    cases c with
    | normal v =>
      obtain ⟨_,known,d⟩ := unpack r
      obtain ⟨_,invoked,next⟩ := unpack d
      obtain ⟨_,answer,done⟩ := unpack next
      cases done
      exact ⟨x,u,v,t,construct_iff.mp made,guarded pre,get_iff.mpr read,guarded known,
        apply_iff.mp invoked,sameResult_iff.mp (guarded answer)⟩
    | _ => cases r
  · rintro ⟨_,_,_,_,made,pre,read,known,invoked,answer⟩
    refine repack (construct_iff.mpr made) (repack (held pre) (repack (get_iff.mp read) ?_))
    exact repack (held known) (repack (apply_iff.mpr invoked)
      (repack (held (sameResult_iff.mpr answer)) rfl))

theorem intermediate {q n h z} (ok : Step h q z) (atCtor : q.explicit = some n) :
    ∃ x u, Constructed h q x u ∧ Matches u n := by
  obtain ⟨x,u,_,_,made,pre,_⟩ := ok
  rw [before,atCtor] at pre
  exact ⟨x,u,made,sameResult_iff.mp ((Bool.and_eq_true _ _).mp pre).2⟩

end JsProof.Test262.SmClassOverwrite
