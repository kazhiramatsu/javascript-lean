import Test262ArrayLocaleElementsArgsTable

/-!
Two complete nullish loops. A third pass on spy objects occurs only
under the ordinary ECMAScript convention. No conversion of the supplied
sentinel or locale validation occurs during the nullish traversals.
The definition of the optional argument vector follows ECMA-402 §20.5.1.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Args
open ProtoRealm.Read (take Reader)
open JsProof.Test262.Runtime (Lexeme)
open GeneratorMeta (ascii)

inductive Kind where
  | undefined | null | callback

def Assertion (intl : Bool) (r : Row) : Kind → Prop
  | .undefined => Seen .undef (parameters intl r.actual) initial []
  | .null => Seen (.primitive .null) (parameters intl r.actual) initial []
  | .callback =>
    Invocation.Invoked observer initial (.object 0) labelKey (parameters intl r.actual)
      (.normal (str "ok"),final) ∧
    Seen (.object 0) (parameters intl r.actual) final (ascii "ok")

inductive Loop (h : Heap Unit) (intl : Bool) (kind : Kind) : Nat → List Row → Prop where
  | done : Loop h intl kind k []
  | next : Entry h k r → Assertion intl r kind → Loop h intl kind (k+2) rs →
      Loop h intl kind k (r::rs)

theorem loop {h k rs intl kind} (installed : Entries h k rs)
    (checked : ∀ r, Assertion intl r kind) : Loop h intl kind k rs := by
  induction installed with
  | nil => exact .done
  | cons row _ ih => exact .next row (checked _) ih

structure Passed (p : Program) : Prop where
  active : 0 < p.rows.length
  calls : Collected (table p.rows) 4 (references 5 p.rows)
  undefined : ∀ intl, Loop (table p.rows) intl .undefined 5 p.rows
  null : ∀ intl, Loop (table p.rows) intl .null 5 p.rows
  spy : Loop (table p.rows) false .callback 5 p.rows

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨seen,rows⟩ := iterated ok
  have active := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  exact ⟨active,seen,fun _ => loop rows (fun _ => undefined _),
    fun _ => loop rows (fun _ => null _),
    loop rows (fun _ => ⟨checks _,calls _⟩)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

end Args
end JsProof.Test262.ArrayLocaleElements
