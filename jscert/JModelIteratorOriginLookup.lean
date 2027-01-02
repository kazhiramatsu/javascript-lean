import JModelIteratorOriginInput
import JModelArrayIteratorEntry
import FlowClassStringLoan

/-!
Read the Symbol object before using its well-known key. The activation of the borrowed iterator method retains the primitive or boxed receiver and the effects of both property reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorOrigin
open Objects Test262
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence fetch insist emit emit_effect machine)
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open StringScripts.StringFlow (V)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)

open ArrayIteratorVM (load)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open Flow.ObjectEffect (normal normal_iff)

def expect (i : ObjectId) (k : Key) (fuel : Nat) (v : V) : Code World Unit :=
  (load i k fuel).bind fun out => insist (decide (out = .normal v)) (.done ())

theorem load_iff {i : ObjectId} {k : Key} {fuel : Nat} {h t : World} {r : Objects.Completion V} :
    Ends (load i k fuel) h r t ↔ Get getter h i k (.object i) fuel (r,t) :=
  ArrayLengthVM.read_iff (out := (r,t))

theorem expect_iff {i : ObjectId} {k : Key} {fuel : Nat} {h t : World} {v : V} :
    Ends (expect i k fuel v) h () t ↔ Get getter h i k (.object i) fuel (.normal v,t) := by
  rw [expect,AsyncMachine.bind,← load_iff]
  constructor
  · rintro ⟨r,u,got,guarded⟩
    rw [AsyncMachine.checked,decide_eq_true_eq] at guarded
    obtain ⟨rfl,done⟩ := guarded
    cases relation.mp done
    exact got
  · intro got
    exact ⟨_,_,got,AsyncMachine.checked.mpr ⟨decide_eq_true rfl,relation.mpr .done⟩⟩

def constant (base : ObjectId) (c : Symbols.Constant) : Code World Unit :=
  normal (load base (key "Symbol") 3) fun
    | .object i => expect i (key c.name) 3 (.symbol c.id)
    | _ => .blocked "expected the Symbol object"

theorem constant_iff {base : ObjectId} {c : Symbols.Constant} {h u : World} :
    Ends (constant base c) h () u ↔ ∃ i t,
      Get getter h base (key "Symbol") (.object base) 3 (.normal (.object i),t) ∧
      Get getter t i (key c.name) (.object i) 3 (.normal (.symbol c.id),u) := by
  rw [constant,relation,normal_iff]
  constructor
  · rintro ⟨v,t,first,second⟩
    cases v with
    | object i =>
      exact ⟨i,t,load_iff.mp (relation.mpr first),expect_iff.mp (relation.mpr second)⟩
    | _ => cases second
  · rintro ⟨i,t,first,second⟩
    exact ⟨.object i,t,relation.mp (load_iff.mpr first),relation.mp (expect_iff.mpr second)⟩

def lookup (v : V) : Code World Unit :=
  (constant 36 .iterator).bind fun _ => resolve StringIteration.iterator v

theorem lookup_iff {v : V} {h u : World} : Ends (lookup v) h () u ↔ IteratorLookup.Found h v u := by
  rw [lookup,AsyncMachine.bind]
  constructor
  · rintro ⟨_,t,found,called⟩
    exact ⟨t,constant_iff.mp found,resolve_iff.mp (relation.mp called)⟩
  · rintro ⟨t,found,called⟩
    exact ⟨(),t,constant_iff.mpr found,relation.mpr (resolve_iff.mpr called)⟩

end JsProof.JSCert.Registered.IteratorOrigin
