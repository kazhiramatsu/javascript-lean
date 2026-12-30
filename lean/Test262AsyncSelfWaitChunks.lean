import Test262AsyncSelfWaitFrontier

/-!
Kernel checks on small disjoint portions of the same stateful identity chain. Each equality is polymorphic in the unchanged world.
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

theorem step11 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 0) =
      some (frontier h 11) := by rfl

theorem step22 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 11) =
      some (frontier h 22) := by rfl

theorem step33 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 22) =
      some (frontier h 33) := by rfl

theorem step44 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 33) =
      some (frontier h 44) := by rfl

theorem step55 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 44) =
      some (frontier h 55) := by rfl

theorem step66 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 55) =
      some (frontier h 66) := by rfl

theorem step77 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 66) =
      some (frontier h 77) := by rfl

theorem step88 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 77) =
      some (frontier h 88) := by rfl

theorem step99 (strict : Bool) (h : World) :
    segment (resume strict fixed) (List.replicate 11 .pass) (frontier h 88) =
      some (frontier h 99) := by rfl

end JsProof.Test262.AsyncSelfWait
