import Test262TemporalConstructorInfinityRun

/-!
The checked fragment tree spells the exact original body. Every accepted Script has a concrete execution as well as a proof for all initial realms satisfying its context.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}
variable {v : V} {vs : List V} {mon : Bool} {log : Log} {k : Nat}
open TemporalTypes (Available)
open TemporalStringPrecision (Bound bound)
variable {a d : ObjectId} {ns : List Row}

structure Certificate (body : String) where
  tree : IteratorFragments.Chunk read true body
  program : Program
  parsed : assemble tree.items = some program
  accepted : check program = true

def Origin (strict : Bool) (effective : String) (p : Program) :=
  ∃ header body items, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells read true items body ∧ assemble items = some p

def Pass (strict : Bool) (effective : String) :=
  ∃ p, Origin strict effective p ∧ Verified strict p ∧
    ∃ r sym, ∃ w t : World Unit, Context r sym p.target w ∧ Executed strict r sym p w t

theorem pass {src header body : String} (cert : Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) := by
  have run := verified cert.accepted strict
  exact ⟨_,⟨header,body,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parsed⟩,
    run,realized run⟩

end JsProof.Test262.TemporalConstructorInfinity
