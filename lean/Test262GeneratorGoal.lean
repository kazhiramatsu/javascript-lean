import Test262GeneratorGoalChecks
import Test262Reflexivity

/-!
Dynamic-function assertions in a fresh Script realm. The source
asserts SyntaxError in four constructor families and checks the
constructor identity on the actual error object. An optional helper
probe separately queries the intrinsic before new GeneratorFunction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorGoal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii World generatorBase generatorCtor functionCtor generatorProto)

def check (helpers : Bool) : Program → Bool
  | .pair k a b => !helpers && (fails k a .body && fails k b .parameters)
  | .enclosing a b c =>
    !helpers && (valid a && (fails .generator b .combined && fails .generator c .combined))
  | .probe => helpers

structure Caught (k : Family) (xs : List Text) (i : Site) (h : Store) : Prop where
  syntaxRule : SyntaxError k xs i
  raises : signal k xs i h = some (.object (thrown h).1,(thrown h).2)
  constructorRead : Observed h

theorem caught {k xs i h} (ok : fails k xs i = true) (installed : tag h) :
    Caught k xs i h :=
  ⟨failed ok,signal_iff.mpr (failed ok),observed installed⟩

def Passed (helpers : Bool) : Program → Prop
  | .pair k a b =>
    helpers = false ∧
    (∃ h, target k = some (k.ctor,h) ∧ (h.role k.ctor).callable = true) ∧
    Caught k a .body ErrorFamily.initial ∧
    Caught k b .parameters (thrown ErrorFamily.initial).2
  | .enclosing a b c =>
    helpers = false ∧
    (∃ h, bind false = some h ∧ h.read generatorName = some (.object generatorCtor) ∧
      (h.role generatorCtor).callable = true ∧ Created h a) ∧
    Caught .generator b .combined ErrorFamily.initial ∧
    SyntaxError .generator c .combined ∧ Enters c (thrown ErrorFamily.initial).2
  | .probe => helpers = true ∧ Constructor

theorem checked {helpers p} (ok : check helpers p = true) : Passed helpers p := by
  cases p with
  | pair k a b =>
    cases helpers with
    | true => cases ok
    | false =>
      rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
      exact ⟨rfl,reached k,caught ok.2.1 start,caught ok.2.2 (kept start)⟩
  | enclosing a b c =>
    cases helpers with
    | true => cases ok
    | false =>
      rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
      obtain ⟨_,good,direct,deferred⟩ := ok
      have syntaxRule := failed deferred
      have setup : ∃ h, bind false = some h ∧ h.read generatorName = some (.object generatorCtor) ∧
          (h.role generatorCtor).callable = true ∧
          h.data generatorCtor (key "prototype") = some (.object generatorBase) :=
        ⟨_,rfl,rfl,rfl,rfl⟩
      obtain ⟨h,first,name,call,link⟩ := setup
      exact ⟨rfl,⟨h,first,name,call,created link good⟩,caught direct start,syntaxRule,
        enters syntaxRule (kept start)⟩
  | probe => exact ⟨ok,intrinsic⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : check helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,checked yes⟩

end JsProof.Test262.GeneratorGoal
