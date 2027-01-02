import JModelGeneratorAwaitStatic

/-!
Every client begins in the same Script realm. The two registered
templates select their own mode. Implicit globals require sloppy mode,
while strict and non-strict calls share the receiver-sensitive machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AwaitBinding
open Test262 GeneratorAwait Flow.Linear AsyncMachine
open LiteralMethod (initial globalId)
open GeneratorMeta (key num)

def Completed (strict : Bool) : GeneratorAwait.Program → Prop
  | .call n x => ∃ t, Ends (identityCall strict (num n)) initial (num x) t
  | .nested star n x => ∃ t, Ends (nestedCall star strict (num n)) initial (num x) t
  | .named star => ∃ t, Ends (namedExpression star) initial () t
  | .reference kind n a b =>
    ∃ t, Ends (referenceCall kind (num n)) initial ⟨num a,num b,phases kind⟩ t
  | .implicit n =>
    strict = false ∧ ∃ t,
      Ends (assign strict "yield" (num n)) initial (.normal (num n)) t ∧
      LiteralMethod.own t globalId (key "yield") = some (.data (num n) true true true)

theorem completed {strict : Bool} {p : GeneratorAwait.Program} :
    Completed strict p ↔ Executes strict p := by
  cases p with
  | call => exact identity_iff
  | nested => exact nested_iff
  | reference => exact reference_iff
  | named star =>
    rw [Completed,Executes]
    constructor
    · rintro ⟨_,run⟩
      obtain ⟨rfl,log,free,_⟩ := names run
      rw [relation,runs_iff,named_eq] at run
      cases eq : binding star <;> rw [eq] at run <;> cases run
      exact ⟨rfl,log,free⟩
    · rintro ⟨eq,_,_⟩
      exact ⟨_,relation.mpr (runs_iff.mpr (by rw [named_eq,eq]; rfl))⟩
  | implicit n =>
    rw [Completed,Executes]
    constructor
    · rintro ⟨rfl,t,run,own⟩
      have expected := (sloppy_put (num n)).1
      cases (unique expected run).2
      exact ⟨rfl,put_iff.mp (AsyncMachine.bind.mpr ⟨_,_,run,relation.mpr .done⟩),own⟩
    · rintro ⟨rfl,written,own⟩
      obtain ⟨result,t,run,last⟩ := AsyncMachine.bind.mp (put_iff.mpr written)
      have expected := (sloppy_put (num n)).1
      obtain ⟨same,store⟩ := unique expected run
      cases same
      cases store
      exact ⟨rfl,_,run,own⟩

theorem file {strict : Bool} {src : String} :
    Accepted machine initial lexAll parse strict src (Completed strict) ↔
      GeneratorAwait.Pass strict src := by
  rw [accepted_iff,GeneratorAwait.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl completed)

end JsProof.JSCert.Registered.AwaitBinding
