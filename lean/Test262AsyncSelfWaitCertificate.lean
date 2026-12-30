import Test262AsyncSelfWaitChunks

/-!
Join the setup and tail components and all one hundred identity reactions by exact machine equalities. The resulting proposition uses the unabridged interpreter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfWait
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)
open AsyncSelfDone (tail real clean Completed)

theorem parts : schedule 100 = prefixJobs ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs))))))))) := by rfl

theorem route (strict : Bool) :
    follow (resume strict fixed) (schedule 100) (initial strict) =
      follow (resume strict fixed) finalJobs (frontier (initial strict).world 99) := by
  rw [parts]
  let h := (initial strict).world
  refine (join (registered_all strict) (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs)))))))))).trans ?_
  refine (join (step11 strict h) (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs))))))))).trans ?_
  refine (join (step22 strict h) (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs)))))))).trans ?_
  refine (join (step33 strict h) (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs))))))).trans ?_
  refine (join (step44 strict h) (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs)))))).trans ?_
  refine (join (step55 strict h) (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs))))).trans ?_
  refine (join (step66 strict h) (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs)))).trans ?_
  refine (join (step77 strict h) (List.replicate 11 Mark.pass ++ (List.replicate 11 Mark.pass ++ finalJobs))).trans ?_
  refine (join (step88 strict h) (List.replicate 11 Mark.pass ++ finalJobs)).trans ?_
  exact join (step99 strict h) finalJobs

theorem finished (strict : Bool) :
    (follow (resume strict fixed) finalJobs (frontier (initial strict).world 99) >>=
      clean 3) = some () := by
  cases strict <;> rfl

theorem certified (strict : Bool) : (run strict fixed).isSome = true := by
  have out : (follow (resume strict fixed) (schedule 100) (initial strict) >>= clean 3) =
      some () := by rw [route];exact finished strict
  exact finishable (p := fixed) (first strict) out

theorem fixed_approved : approved fixed = true :=
  by rw [approved,certified,certified]; rfl

theorem uninterrupted (strict : Bool) :
    ∃ t, run strict fixed = some t ∧ Silent strict t.observed t.waiting ∧
      t.active.world = t.waiting.world ∧ t.active.host = [[.undef]] ∧
      ∀ ticks, drain (AsyncSelfThrow.resume strict) ticks t.waiting = some t.waiting := by
  obtain ⟨u,eq,trace⟩ := complete.mp (certified strict)
  obtain ⟨quiet,same,_,_,done,_,stable⟩ := trace.checkpoint
  exact ⟨u,eq,quiet,same,done,stable⟩

end JsProof.Test262.AsyncSelfWait
