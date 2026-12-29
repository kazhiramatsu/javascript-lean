import ObjectArrayLocaleBounds
import Test262ArrayLocaleElementsCalls

/-!
Count all callbacks and derive their checked binary64 additions. For
arbitrary separators, reaching the computed answer in our bounded string
model is equivalent to representability of the final concatenation.
The original assertions compare the projected counter by strict equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArrayJoin (render)

def Layout.parts (l : Layout) := l.items.map Cell.text
def Layout.final (l : Layout) := count 0 l.items

def Result (l : Layout) (sep : Text) (args : List V) :=
  ArrayLocale.Ran ops (l.heap 0) (.object 3) sep args
    (.normal (render sep 0 [] l.parts),l.heap l.final) l.parts.length

def verify (p : Program) :=
  decide (p.input.items.length ≤ Arrays.maxLength ∧ p.input.final = p.expected)

structure Passed (p : Program) : Prop where
  initialized : Prepared p.input
  exact : ∀ n, n < p.input.final → CountedLoop.Increment n
  calls : ∀ n args, Invocation.Invoked observer (p.input.heap n)
    (.object 0) ObjectLocale.localeKey args (.normal .undef,p.input.heap (n+1))
  semantics : ∀ sep args, Result p.input sep args ↔
    (render sep 0 [] p.input.parts).length ≤ 9007199254740991
  asserted : (Number.ofNat p.input.final).strictEqual (.ofNat p.expected) = true

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨small,answer⟩ := of_decide_eq_true ok
  refine ⟨built _ small,?_,called p.input,?_,?_⟩
  · intro n h
    have bound : p.input.final ≤ p.input.items.length := by
      have b := bounded 0 p.input.items
      rw [Nat.zero_add] at b
      exact b
    exact CountedLoop.exact_increment (Nat.le_trans h
      (Nat.le_trans bound (Nat.le_trans small (by decide))))
  · intro sep args
    exact ArrayLocale.pieces_iff (measured _ small args) (picks small (fun i => by rw [Nat.zero_add]) args 0)
  · rw [answer]
    exact (Number.strictEqual_self _).mpr (Number.natural_not_nan _)

theorem tooLong {sep : Text} (len : sep.length = 9007199254740991) (args : List V) :
    ¬ Result .inherited sep args := by
  intro actual
  have bound := ArrayLocale.Ran.fits actual
  change ((GeneratorMeta.ascii "undefined" ++ sep) ++ GeneratorMeta.ascii "undefined").length ≤ _ at bound
  rw [List.length_append,List.length_append,len] at bound
  exact (by decide : ¬(9 + 9007199254740991 + 9 ≤ 9007199254740991)) bound

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.ArrayLocaleElements
