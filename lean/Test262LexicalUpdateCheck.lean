import Test262LexicalUpdateClassic
import Test262LexicalUpdateIterable
import Test262LexicalInitAttempt

/-!
One positive callback observation checks the actual TypeError constructor. The transfer argument reconstructs each complete loop and the untouched surrounding bindings for arbitrary stores and both strictnesses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalUpdate
open LexicalInit (Site Store Chain throws throws_iff bind)
open ForOf.Lexical (Atom num)
open GeneratorMeta (unpack repack)

inductive Program where
  | classic (initial limit : Nat)
  | enumeration (iterate : Bool) (a b c : Nat)
  deriving Lean.ToExpr

def Program.reaches : Program → Bool
  | .classic a n => inside a n
  | .enumeration .. => true

def Program.argument : Program → Atom
  | .classic a _ => num a
  | .enumeration iterate a _ _ => initialValue iterate a

def Program.control (strict : Bool) (i : Site) (env : Chain) (s : Store) : Program → Prop
  | .classic a n =>
    ClassicFor.Execution (machine strict i env a n) [] 1 (some s)
      ⟨.increment,.raised .typeError,some (active i true (num a) s)⟩
  | .enumeration iterate a b c =>
    ForOf.Sparse.Literal (slots a b c) (array a b c) ∧
    (if iterate then
      ForOf.Sparse.Pull .direct (array a b c) 0
        (.value (num a),ForOf.Sparse.realm (array a b c))
     else Objects.ForIn.Step (ForOf.Sparse.realm (array a b c)) (Objects.ForIn.start 0)
      (.emit [48] current)) ∧
    ∀ counts, loop strict iterate a b c i env s counts =
      some ⟨env,active i true (initialValue iterate a) s,
        .raised .typeError,totals iterate counts⟩

def attempt (p : Program) (strict : Bool) (i : Site) (env : Chain) (s : Store) :=
  post strict (bind i true env) (active i true p.argument s)

def check (p : Program) :=
  p.reaches && (LexicalInit.throws .typeError (attempt p false 0 [] [])).isSome

structure Observation (p : Program) (strict : Bool) (i : Site) (env : Chain) (s : Store) : Prop where
  control : p.control strict i env s
  trapped : LexicalInit.throws .typeError (attempt p strict i env s) =
    some (.immutable i,active i true p.argument s)
  outer : ∀ j, i ≠ j →
    LexicalInit.lookup j (active i true p.argument s) = LexicalInit.lookup j s

def Observed (p : Program) :=
  p.reaches = true ∧ ∀ strict i env s, Observation p strict i env s

theorem checked {p : Program} (hit : p.reaches = true) (ok : Computes p.argument)
    (strict i env s) : Observation p strict i env s := by
  obtain ⟨_,failure,frame⟩ := assigned i env s strict p.argument ok
  refine ⟨?_,throws_iff.mpr ⟨failure,rfl⟩,frame⟩
  cases p with
  | classic a n => exact classic strict i env s hit ok
  | enumeration iterate a b c =>
    refine ⟨literal a b c,?_,fun counts => iteration strict iterate a b c i env s counts ok⟩
    cases iterate with
    | true => exact first_value ..
    | false => exact first_key ..

theorem reached {p strict i env s out} (done : attempt p strict i env s = some out) :
    Computes p.argument := by
  have read := LexicalInit.ready (env := bind i true env) (i := i) rfl
    (LexicalInit.own i true p.argument (LexicalInit.reserve i true s)) strict
  obtain ⟨_,found,done⟩ := unpack done
  cases Option.some.inj (found.symm.trans read)
  obtain ⟨n,converted,done⟩ := unpack done
  obtain ⟨x,add,_⟩ := unpack done
  exact ⟨n,x,converted,add⟩

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨enter,h⟩
    cases result : LexicalInit.throws .typeError (attempt p false 0 [] []) with
    | none => rw [result] at h; cases h
    | some out =>
      obtain ⟨fault,t⟩ := out
      exact ⟨enter,checked enter (reached (throws_iff.mp result).1)⟩
  · rintro ⟨enter,proved⟩
    rw [(proved false 0 [] []).trapped]
    exact ⟨enter,rfl⟩

end JsProof.Test262.LexicalUpdate
