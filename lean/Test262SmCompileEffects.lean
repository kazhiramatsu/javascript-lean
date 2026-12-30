import Test262SmCompileOrder

/-!
Thrown SyntaxError and handler use identical constructor identity. A disabled host instead creates EvalError. Both exceptions preempt the getter. The bound target and its observable flag survive the catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCompile
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open Objects.Reflection

def syntaxWorld (f : Kind) (s : Text) :=
  ((ready f s).allocate {prototype := some 13}).2

def thrown : V := .object (ready .ordinary []).nodes.length

def invoked (f : Kind) (resume : Resume) : Action := fun h => do
  let (r,t) ← Construct.run enabled ops 1 (build true f resume) h
    (.object ctor) (.object args) (some (.object bound))
  match r with
  | .throwValue e => some (.thrown e,t)
  | .normal value => some (.normal (some value),t)
  | .typeError => none

def catchSyntax := TryCatch.catchAs "thrown" (HarnessSelf.catches false (.object 12) [])

def Caught (f s resume) :=
  let h := ready f s
  let t := syntaxWorld f s
  invoked f resume h = some (.thrown thrown,t) ∧
  property t thrown "constructor" = some (.object 12) ∧
  TryFlow.Execution .undef (invoked f resume) (some catchSyntax) none h
    (.returned .undef,t) ∧
  t.nodes.length = h.nodes.length+1 ∧ t.extra = h.extra

theorem caught (f tail resume) : Caught f (64::tail) resume := by
  let s := 64::tail
  let t := syntaxWorld f s
  have hit : invoked f resume (ready f s) = some (.thrown thrown,t) := by
    unfold invoked
    have ok := syntax_before_read f tail resume
    unfold reflect at ok
    dsimp only [s]
    rw [ok];rfl
  have handled : catchSyntax thrown t = some (.returned .undef,t) := rfl
  exact ⟨hit,rfl,TryFlow.caught hit handled,rfl,rfl⟩

theorem distinct_host (f s resume) :
    reflect false f s resume ≠ some (project (throwNative (ready f s) 13)) := by
  rw [host_first]
  intro bad
  have mismatch : some (.object 6 : V) = some (.object 12) :=
    (show some (.object 6 : V) = property (throwNative (ready f s) 7).2 thrown "constructor" by rfl).trans
      ((congrArg (fun out : Option (Outcome TryCatch.State V) =>
        out.bind (fun z => property z.2 thrown "constructor")) bad).trans rfl)
  cases mismatch

theorem no_get (f tail strict) :
    fetch strict "getProtoCalled" (syntaxWorld f (64::tail)) = some (flag false) ∧
    fetch strict "newTarget" (syntaxWorld f (64::tail)) = some (.object bound) ∧
    (syntaxWorld f (64::tail)).node bound = some installed := by
  cases strict <;> cases f <;> exact ⟨rfl,rfl,rfl⟩

theorem constructor_not_literal (f : Kind) (other : f ≠ .ordinary) :
    f.capability.constructor = false ∧ enabled (ready f []) ctor = true := by
  cases f <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (other rfl)

def Witness (f : Kind) (s : Text) (expect : Bool) :=
  Body (grammar f) (wrapped s) false ∧ expect = false ∧
  (∀ resume, Caught f s resume) ∧
  (∀ strict, fetch strict "getProtoCalled" (syntaxWorld f s) = some (flag expect)) ∧
  (∀ strict, fetch strict "getProtoCalled" (mark (ready f s)) = some (flag true)) ∧
  (∀ resume, reflect false f s resume ≠ some (project (throwNative (ready f s) 13)))

theorem at_first (fail : Body g s false) : ∃ tail, s = 10::64::tail := by
  cases fail;exact ⟨_,rfl⟩

theorem witness_iff :
    Witness f s expect ↔ (∃ tail, s = 64::tail) ∧ expect = false := by
  constructor
  · rintro ⟨entered,no,_⟩
    refine ⟨?_,no⟩
    obtain ⟨_,eq⟩ := at_first entered
    cases s with
    | nil => cases eq
    | cons u tail =>
      have e := (List.cons.inj (List.cons.inj eq).2).1
      cases e;exact ⟨tail,rfl⟩
  · rintro ⟨⟨tail,rfl⟩,rfl⟩
    exact ⟨first_unit tail,rfl,caught f tail,fun strict => (no_get f tail strict).1,
      fun strict => (getter_effect f _ strict).2.2, distinct_host f _⟩

end JsProof.Test262.SmCompile
