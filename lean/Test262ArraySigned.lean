import Test262ArraySignedObserve

/-!
ToLength clamps large inputs before the pop. A pop at the maximum
safe length reads and deletes one key. The profile avoids any large
loop by rejecting non-pop positive lengths larger than 16.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySigned
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ArrayCoercion (src Memory Book inert)
open Compound.ArithmeticNumber (quotient)
open KeyedTable.Read (number)

set_option exponentiation.threshold 4096
def log : Input → List Conversion.Hint
  | .primitive _ => []
  | .boxed _ => [.number]

def enabled (t : Trial) : Bool :=
  match t.method,t.length with
  | .ends .pop,_ | _,.boxed _ => true
  | _,.primitive x => decide (ArraySearch.toLength (ArraySearch.truncate x) ≤ 16)

def step (h : Memory) (t : Trial) : Option Memory := do
  guard (enabled t)
  let (v,a) ← input h t.length
  let b ← ArrayCoercion.set a src lengthKey v
  let (.normal (.primitive d),c) ← ArrayCoercion.call b src t.method.goal | none
  guard (Harness.strict d t.result)
  let result ← Indexed.read c src lengthKey
  guard (check v result t.check)
  guard (decide (c.extra.log = log t.length))
  return c

structure Step (h : Memory) (t : Trial) (c : Memory) : Prop where
  actual : ∃ v a b d w,
    Supplied h t.length v a ∧
    Set inert a src lengthKey v (.object src) a.nodes.length (.normal true,b) ∧
    ArrayCoercion.Called b src t.method.goal (.normal (.primitive d),c) ∧
    Harness.strict d t.result = true ∧
    Get inert c src lengthKey (.object src) c.nodes.length (.normal w,c) ∧
    Observed v w t.check
  calls : c.extra.log = log t.length

theorem stepped {h t c} (ok : step h t = some c) : Step h t c := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨v,a⟩,eval,ok⟩ := unpack ok
  obtain ⟨b,set,ok⟩ := unpack ok
  obtain ⟨⟨out,u⟩,call,ok⟩ := unpack ok
  cases out with
  | normal x =>
    cases x with
    | primitive d =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      obtain ⟨w,get,ok⟩ := unpack ok
      obtain ⟨_,test,ok⟩ := unpack ok
      obtain ⟨_,logs,last⟩ := unpack ok
      cases last
      exact ⟨⟨v,a,b,d,w,supplied eval,ArrayCoercion.set_rule set,ArrayCoercion.called call,
        guarded eq,Indexed.get_data get _,observed (guarded test)⟩,
        of_decide_eq_true (guarded logs)⟩
    | _ => cases ok
  | _ => cases ok

def run (h : Memory) : List Trial → Bool
  | [] => true
  | t::ts => match step h t with
    | none => false
    | some u => run u ts

inductive Steps : Memory → List Trial → Memory → Prop where
  | stop : Steps h [] h
  | more : Step h t u → Steps u ts v → Steps h (t::ts) v

theorem ran {h : Memory} {ts : List Trial}
    (ok : run h ts = true) : ∃ v, Steps h ts v := by
  induction ts generalizing h with
  | nil => exact ⟨_,.stop⟩
  | cons t ts ih =>
    rw [run] at ok
    cases got : step h t with
    | none => rw [got] at ok;cases ok
    | some u =>
      rw [got] at ok
      obtain ⟨v,tail⟩ := ih ok
      exact ⟨v,.more (stepped got) tail⟩

def verify (p : Program) :=
  match start p.mode with
  | none => false
  | some h => run h p.tests

def Passed (p : Program) := ∃ h v, Started p.mode h ∧ Steps h p.tests v

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify] at ok
  cases init : start p.mode with
  | none => rw [init] at ok;cases ok
  | some h =>
    rw [init] at ok
    obtain ⟨v,exec⟩ := ran ok
    exact ⟨h,v,started init,exec⟩
end JsProof.Test262.ArraySigned
