import Test262AsyncSelfWaitSlice

/-!
A proposed compact checkpoint includes every private slot and every shadowed table entry. Kernel reduction checks it against the actual one hundred registrations and the live adoption job. No heap field is replaced.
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

def fixed : Program := ⟨100,0⟩

abbrev Table := List (Nat × Async.Promise Label)

def history : Nat → Table
  | 0 => [(5,.pending []),(4,.settled void),(4,.pending []),
      (2,.pending [.finish 3]),(3,.pending []),(1,.pending [.compare 2]),
      (2,.pending []),(1,.pending []),(0,.settled void),(0,.pending [])]
  | n+1 => (n+5,.pending [.pass (n+6)])::(n+6,.pending [])::history n

def records : Nat → Table
  | 0 => (104,.pending [.relay 1 105])::(105,.pending [])::(5,.settled void)::history 99
  | n+1 => (n+6,.settled void)::records n

def frontier (h : World) (n : Nat) : State :=
  let job := if n = 99 then Label.relay 1 105 else Label.pass (n+6)
  {world := h, jobs := {fresh := 106,table := records n,queue := [(job,void)]}}

def initial (strict : Bool) :=
  ((seed strict (waiting strict)).getD (0,{world := AsyncSelf.initial})).2

theorem first (strict : Bool) : seed strict (waiting strict) = some (3,initial strict) := by
  cases strict <;> rfl

theorem registered_all (strict : Bool) :
    segment (resume strict fixed) prefixJobs (initial strict) =
      some (frontier (initial strict).world 0) := by
  cases strict <;> rfl

end JsProof.Test262.AsyncSelfWait
