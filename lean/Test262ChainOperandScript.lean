import Test262ChainOperandCall
import Test262ChainOperandChoice

/-!
The ordinary call, String conversion and spread call must all return their source-level expected values. Only a fully exhausted array iterator, the correct result and the ordered log discharge the last check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainOperand
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open Objects.Iteration

namespace Call
open Spread (Log)

theorem materialized {h xs out} (ok : Spread.arguments h xs = some out) :
    ∃ t, out = (.normal xs,t) ∧ Spread.Delivered h xs t := by
  have same := ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨w,_,eq⟩ := unpack ok
  cases eq
  exact ⟨w.heap,rfl,Spread.arguments_iff.mp same⟩

theorem spread_iff {d h ns v t} :
    evaluate d h (.object user) (.spread ns) = some (.normal v,t) ↔
    Spread.Delivered h (ns.map num) t ∧ body (.ofNat d) (ns.map num) = some v := by
  constructor
  · intro ok
    cases generated : Spread.arguments h (ns.map num) with
    | none =>
      change chain (chain (Spread.arguments h (ns.map num)) _) _ = _ at ok
      rw [generated] at ok
      cases ok
    | some out =>
      obtain ⟨u,rfl,trace⟩ := materialized generated
      have actual : args h (.spread ns) = some (.normal (ns.map num),u) := generated
      rw [called actual,result,ite_eq_left rfl] at ok
      obtain ⟨_,got,eq⟩ := Objects.Assign.map_some ok
      cases eq
      exact ⟨trace,got⟩
  · rintro ⟨delivered,got⟩
    exact run_iff.mpr (applied delivered got).1

structure Test where
  fallback : Nat
  a : Nat
  b : Nat
  answer : Nat
  regularMessage : Text
  source : Nat
  spelling : Text
  stringMessage : Text
  x : Nat
  y : Nat
  z : Nat
  total : Nat
  spreadMessage : Text
  deriving Lean.ToExpr

def probe (d : Nat) (h : Heap Log) (id : ObjectId) (a : Arguments) (expected : V) :
    Option (Heap Log) := do
  let (.normal v,t) ← evaluate d h (.object id) a | none
  guard (v = expected)
  pure t

theorem probe_iff {d h id a expected t} :
    probe d h id a expected = some t ↔
    Runs (ops d) h (.value (.object id)) [.next true (.apply a)] (.normal expected,t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,ran,ok⟩ := unpack ok
    cases c with
    | typeError | throwValue => cases ok
    | normal v =>
      obtain ⟨_,tested,eq⟩ := unpack ok
      cases eq
      have same : v = expected := allowed tested
      rw [same] at ran
      exact run_iff.mp ran
  · intro history
    exact repack (run_iff.mpr history) (repack (permit rfl) rfl)

def test (p : Test) : Option (Heap Log) := do
  let t ← probe p.fallback start user (.regular [p.a,p.b]) (num p.answer)
  let u ← probe p.fallback t builtin (.regular [p.source]) (.primitive (.text p.spelling))
  probe p.fallback u user (.spread [p.x,p.y,p.z]) (num p.total)

def History (p : Test) (w : Heap Log) : Prop :=
  let d := p.fallback
  ∃ t u,
    Runs (ops d) start (.value (.object user)) [.next true (.apply (.regular [p.a,p.b]))]
      (.normal (num p.answer),t) ∧
    Runs (ops d) t (.value (.object builtin)) [.next true (.apply (.regular [p.source]))]
      (.normal (.primitive (.text p.spelling)),u) ∧
    Spread.Delivered u ([p.x,p.y,p.z].map num) w ∧
    body (.ofNat d) ([p.x,p.y,p.z].map num) = some (num p.total)

theorem test_iff {p w} : test p = some w ↔ History p w := by
  constructor
  · intro ok
    obtain ⟨t,first,ok⟩ := unpack ok
    obtain ⟨u,second,last⟩ := unpack ok
    exact ⟨t,u,probe_iff.mp first,probe_iff.mp second,
      spread_iff.mp (run_iff.mpr (probe_iff.mp last))⟩
  · rintro ⟨_,_,a,b,c⟩
    exact repack (probe_iff.mpr a) (repack (probe_iff.mpr b)
      (probe_iff.mpr (run_iff.mp (spread_iff.mpr c))))

def check (p : Test) :=
  match test p with
  | none => false
  | some h => decide (h.extra = [num p.x,num p.y,num p.z])

def Valid (p : Test) := ∃ w, History p w ∧ w.extra = [num p.x,num p.y,num p.z]

theorem check_iff {p} : check p = true ↔ Valid p := by
  constructor
  · intro ok
    unfold check at ok
    cases done : test p with
    | none => rw [done] at ok;cases ok
    | some w =>
      rw [done] at ok
      exact ⟨w,test_iff.mp done,of_decide_eq_true ok⟩
  · rintro ⟨w,done,ordered⟩
    rw [check,test_iff.mpr done]
    exact decide_eq_true ordered

end Call

end JsProof.Test262.ChainOperand
