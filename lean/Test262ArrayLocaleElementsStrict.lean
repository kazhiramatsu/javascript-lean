import Test262ArrayLocaleElementsStrictWorld
import ObjectArrayLocaleBounds
import Test262TypedLocaleFormatLiteral

/-!
Constrain the original program to strict mode. The getter and method
both see the original Boolean. Return and capture are checked separately.
A separator need not have any particular spelling for the equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Strict
open ObjectLocale (patch initial)
open TypedLocaleFormat.Literal (ReadsSeparator reads)

def answer (sep : Text) := (fragment ++ sep) ++ fragment

def Result (p : Program) (sep : Text) (args : List V) :=
  ArrayLocale.Ran ops (start p) (.object 40) sep args (.normal (answer sep),last p) 2

theorem result_iff {p : Program} {sep : Text} {args : List V} :
    Result p sep args ↔ (answer sep).length ≤ 9007199254740991 :=
  ArrayLocale.pieces_iff (measured (start p) args) (picks p args)

theorem tooLong {sep : Text} (len : sep.length = 9007199254740991)
    (p : Program) (args : List V) : ¬ Result p sep args := by
  intro actual
  have h := result_iff.mp actual
  rw [answer,List.length_append,List.length_append,len] at h
  exact (by decide : ¬(7 + 9007199254740991 + 7 ≤ 9007199254740991)) h

structure Passed (p : Program) : Prop where
  read : ∀ sep, Text.Representable sep → ReadsSeparator sep
  update : patch (initial true) p.update = some (start p)
  observed : events p = predicted p
  semantics : ∀ sep args, Result p sep args ↔ (answer sep).length ≤ 9007199254740991

theorem sound (p : Program) : Passed p :=
  ⟨fun _ h => reads h.2,patched p,entries p,fun _ _ => result_iff⟩

def Pass (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll true effective ts ∧ parse ts = some p ∧ Passed p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p) :
    Pass (script true src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex true,read,sound p⟩

end Strict
end JsProof.Test262.ArrayLocaleElements
