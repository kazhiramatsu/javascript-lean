import Test262TemplateTailContext

/-!
One executable step and its postconditions. The callee reference is resolved before GetTemplateObject, n-1 is computed in the old activation and the next function enters after PrepareForTailCall. The base case updates the outer binding and normally returns undefined.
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

structure Stop where
  world : State
  stack : Stack
  closure : FunctionReturn.Env
  result : V

inductive Outcome where
  | next (c : Context)
  | done (z : Stop)

def finish (c : Context) : Option Outcome := do
  let .f::ks := c.stack | none
  let old ← fetch "finished" c.bindings.captured
  guard (old = GeneratorMeta.flag false)
  let updated := ("finished",GeneratorMeta.flag true)::c.bindings.captured
  pure (.done ⟨c.world,ks,updated,.undef⟩)

def invoke (p : Program) (c : Context) : Option Outcome := do
  let target ← select p c
  guard (target = Objects.Value.object (setup p).1)
  let (siteId,t) ← request c.world site base parts
  let .primitive (.number n) ← c.bindings.get "n" | none
  let d ← minusOne n
  let stack ← perform (schedule p) c.stack
  pure (.next (activate p t stack target (.object siteId) d))

def step (p : Program) (c : Context) : Option Outcome := do
  let .primitive (.number n) ← c.bindings.get "n" | none
  if n.strictEqual (.ofNat 0) then finish c else invoke p c

def last (p : Program) (w : State) (ks : Stack) : Stop :=
  ⟨w,ks,("finished",GeneratorMeta.flag true)::captured p false,.undef⟩

def replace (p : Program) (ks : Stack) (n : Nat) :=
  current p (hot p).2 ks (.object (hot p).1) n

theorem stop (p w ks a) : step p (current p w ks a 0) = some (.done (last p w ks)) :=
  by cases p <;> rfl

theorem continues (ready : Ready p w) (ks a) (safe : n+1 ≤ limit) :
    invoke p (current p w ks a (n+1)) = some (.next (replace p ks n)) := by
  have actual := (closed p w ks a (n+1)).2.2.2.1
  exact repack (selected p w ks a (n+1)) (repack (permit rfl) (repack (reuse ready)
    (repack actual (repack (predecessor safe) (repack (transfer p ks).1 rfl)))))

theorem next (ready : Ready p w) (ks a) (safe : n+1 ≤ limit) :
    step p (current p w ks a (n+1)) = some (.next (replace p ks n)) := by
  have actual := (closed p w ks a (n+1)).2.2.2.1
  refine repack actual ?_
  change (if (Number.ofNat (n+1)).strictEqual (.ofNat 0) then finish _
    else invoke p (current p w ks a (n+1))) = _
  rw [ite_eq_right (fun eq => Nat.succ_ne_zero n ((test_zero safe).mp eq))]
  exact continues ready ks a safe

/-- The dispatch order and the environment preserved across one transfer.
The receiver from the strict ordinary binding is undefined in either case.
The first argument is precisely the shared cooked array. -/
inductive Transfer (p : Program) : Context → Context → Prop where
  | proper (w ks a n) :
      Ready p w → n+1 ≤ limit →
      select p (current p w ks a (n+1)) = some (.object (setup p).1) →
      request w site base parts = some (hot p) →
      minusOne (.ofNat (n+1)) = some (.ofNat n) →
      perform (stages p [.getTemplate,.subtract,.release]) (.f::ks) = some ks →
      Within (ks.length+p.extra) (schedule p) (.f::ks) (.f::ks) →
      step p (current p w ks a (n+1)) = some (.next (replace p ks n)) →
      Transfer p (current p w ks a (n+1)) (replace p ks n)

theorem transferred (ready : Ready p w) (ks a) (safe : n+1 ≤ limit) :
    Transfer p (current p w ks a (n+1)) (replace p ks n) :=
  .proper w ks a n ready safe (selected p w ks a (n+1)) (reuse ready)
    (predecessor safe) (transfer p ks).2 (bounded p ks) (next ready ks a safe)

theorem Transfer.stepResult (moved : Transfer p c t) : step p c = some (.next t) := by
  cases moved with
  | proper _ _ _ _ _ _ _ _ _ _ _ hit => exact hit

end JsProof.Test262.TemplateTail
