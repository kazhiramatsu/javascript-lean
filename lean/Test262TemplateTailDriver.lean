import Test262TemplateTailTrace

/-!
The Script invokes the IIFE, which calls f(null, $MAX_ITERATIONS) and waits for completion. f returns undefined. The IIFE reads the separately updated captured variable and returns true to the original continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTail
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Compound.ArithmeticNumber (sum)
open Values.Binary64 (integer_bound pack_fields infinity signBit)

def initializeHelper (n : Nat) :=
  assign (VariableHoist.allocate false [key "$MAX_ITERATIONS"]) "$MAX_ITERATIONS" (num n)

def helpers (n : Nat) :=
  (VariableHoist.allocate false [key "$MAX_ITERATIONS"]).put
    (key "$MAX_ITERATIONS") (.data (num n) true true false)

theorem installed (n : Nat) :
    initializeHelper n = some (helpers n) ∧
    global (helpers n) "$MAX_ITERATIONS" = some (num n) := ⟨rfl,rfl⟩

def begin (p : Program) (ks : Stack) (n : Nat) :=
  current p (setup p).2 (.driver::ks) (.primitive .null) n

def entry (p : Program) (ks : Stack) (g : Object) : Option Context := do
  let f ← fetch "f" (captured p false)
  let .primitive (.number n) ← global g "$MAX_ITERATIONS" | none
  pure (activate p (setup p).2 (.f::.driver::ks) f (.primitive .null) n)

theorem started (p ks n) : entry p ks (helpers n) = some (begin p ks n) := by
  have found : fetch "f" (captured p false) = some (.object (setup p).1) := by
    cases p <;> rfl
  exact repack found (repack (installed n).2 rfl)

def resume (z : Stop) : Option (V × Stack) := do
  let .driver::ks := z.stack | none
  let finished ← fetch "finished" z.closure
  pure (finished,ks)

def finishWorld (p : Program) (n : Nat) := finalWorld p (setup p).2 n

def finalState (p : Program) (ks : Stack) (n : Nat) :=
  last p (finishWorld p n) (.driver::ks)

def execute (p : Program) (n : Nat) (ks : Stack) (fuel : Nat) := do
  let g ← initializeHelper n
  let first ← entry p ks g
  resume (← run p fuel first)

structure Execution (p : Program) (n : Nat) (ks : Stack) : Prop where
  pre : initializeHelper n = some (helpers n)
  entry : TemplateTail.entry p ks (helpers n) = some (begin p ks n)
  trace : Completes p (begin p ks n) n (finalState p ks n)
  returned : (finalState p ks n).result = .undef
  script : resume (finalState p ks n) = some (GeneratorMeta.flag true,ks)

theorem arbitrary (p ks) (bounded : n ≤ limit) : Execution p n ks :=
  ⟨(installed n).1,started p ks n,all_inputs (.inl rfl) (.driver::ks) (.primitive .null) bounded,
    rfl,rfl⟩

theorem Execution.budget (actual : Execution p n ks) (fuel : Nat) :
    execute p n ks fuel = if n < fuel then some (GeneratorMeta.flag true,ks) else none := by
  unfold execute
  rw [actual.pre]
  change (TemplateTail.entry p ks (helpers n) >>= _) = _
  rw [actual.entry]
  change (run p fuel (begin p ks n) >>= resume) = _
  rw [actual.trace.exact]
  split
  · exact actual.script
  · rfl

theorem Execution.starting (actual : Execution p n ks) :
    execute p n ks (n+1) = some (GeneratorMeta.flag true,ks) ∧
    execute p n ks n = none := by
  rw [actual.budget,actual.budget,ite_eq_left (Nat.lt_succ_self _),
    ite_eq_right (Nat.lt_irrefl _)]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.TemplateTail
