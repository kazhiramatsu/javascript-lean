import Test262IntlPluralNotationRead
import Test262IntlPluralNotationGate
import ObjectIntlTrials
import ObjectArrayLiteralIterator

/-!
Both source-specific loops execute only after successful array-iterator retrieval. The caller bags contain primitive values or fresh standard String wrappers, and no iteration can modify the arrays. Each relevant error is required to be abrupt at notation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralNotation
open Values Objects


open Objects.Intl
open Objects.Intl.PluralNotation (mode)
open Options (ascii)
open OptionsProjected (Form)
open GeneratorMeta (V str)
open IntlPluralMembers (frame live)
open Iteration.Indexed (Collected plain start)

def vectors (xs : List V) :=
  ∀ sym, Options.Trials.Input sym xs

def casesOf (xs : List V) :=
  let (i,h) := frame.allocate (ArrayJoin.Dense.array id xs)
  ∀ layout, ∃ z, Collected (plain layout) (start h i .value) xs z ∧
    z.heap.node i = some (ArrayJoin.Dense.array id xs) ∧ z.cursor.source = none

theorem iterates {xs} (small : List.length xs ≤ Arrays.maxLength) : casesOf xs :=
  fun layout => Iteration.Indexed.Literal.dense layout (Heap.node_allocate _ _) small

def common := [str "long",str "short"]
def heads := [str "standard",str "scientific",str "engineering"]
def allForms := legal.map fun f => str f.tag

structure Display : Prop where
  fixture : vectors common
  outside : vectors heads
  inside : vectors (common ++ [.undef])
  size : trials.length = 15
  checked : ∀ q ∈ trials, q.Good
  present : ∀ q : Query, q.expected.isSome = true ↔ q.notation = .compact

structure OptionsTest : Prop where
  keys : vectors allForms
  cases : casesOf (bad.map Bad.value)
  plain : ∀ f ∈ legal, Seen ops frame (str f.tag) (.normal (.accepted (ascii f.tag))) ∧
    Query.Good ⟨f,.omit⟩
  boxed : ∀ f ∈ legal, Wrapped f ∧
    Seen StringCalls.ops (boxWorld f) self (.normal (.accepted (ascii f.tag)))
  range : ∀ x ∈ bad, Rejected x ∧ Seen ops frame x.value (.normal .rangeError)
  type : ∀ i, Seen ops frame (.symbol i) .typeError

def verify : Program → Bool
  | .display => decide (trials.length = 15) && trials.all Query.ok
  | .options => decide (allForms.length = 4) && decide (bad.length = 8) &&
      legal.all (fun f => decide (f ≠ .undef) && Query.ok ⟨f,.omit⟩)

def Passed (p : Program) :=
  verify p = true ∧ IntlConstruction.Selected .plural frame ∧
  match p with
  | .display => Display
  | .options => OptionsTest

theorem verified {p} (ok : verify p = true) : Passed p := by
  refine ⟨ok,live,?_⟩
  cases p with
  | display =>
    exact ⟨fun i => Options.Trials.materialized i _ (by decide),
      fun i => Options.Trials.materialized i _ (by decide),
      fun i => Options.Trials.materialized i _ (by decide),rfl,fun q _ => each q,compact_iff⟩
  | options =>
    exact ⟨fun i => Options.Trials.materialized i _ (by decide),iterates (by decide),
      fun f _ => ⟨supplied f,each _⟩,fun f _ => ⟨boxed f,newString f⟩,
      fun x _ => ⟨rejected x,invalid x⟩,rejectedSymbol⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlPluralNotation
