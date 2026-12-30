import Test262IntlPluralOrderRead
import Test262IntlPluralOrderRealm
import ObjectArrayDenseTable
import Test262Reflexivity

/-!
Bind both complete Scripts to every forEach callback, its input construction, the resolved record and both arrays. No host locale value or availability of legacy chaining is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralOrder
open Values Objects


open Objects.Intl
open Objects.Intl.PluralOrder
open Objects.Intl.ResultTable (Names Good Payload)
open ArrayCallback.Dense
open IntlResultOrder.Scene (ordinary)
open IntlConstruction (calls)

def inputs : Bool → List Cell
  | true => [.currency,.unit]
  | false => [.blank,.significant,.fraction]

def input (c : Cell) := Digits.Access.literal c.options

def inGroup (number : Bool) (c : Cell) := decide (c.number = number)

theorem groups (number : Bool) : (inputs number).all (inGroup number) = true := by
  cases number <;> rfl

theorem proper (number : Bool) : Good (upper number) := by
  apply ResultTable.admitted
  cases number <;> kernel_rfl

theorem safe (number : Bool) : ∀ k ∈ upper number, ordinary.own (.string k) = none := by
  have all : (upper number).all (fun k => decide (ordinary.own (.string k) = none)) = true := by
    cases number <;> kernel_rfl
  exact fun k mem => of_decide_eq_true ((Values.checked_all _ _).mp all k mem)

structure Invocation (ks : Names) (c : Cell) : Prop where
  merged : c.number = true →
    ∃ out, Assign.Assigns (Assign.ordinary noCall) c.heap (.object 1) [.object 2,.object 3] out ∧
      out.result = .normal (.object 1) ∧ out.heap.node 1 = some c.merged ∧
      out.heap.node 2 = some (Digits.Access.literal base) ∧ out.heap.node 3 = some (input c)
  ctor : ∀ A next, issued c A next = next (start c).1 [] (.object 11) (start c).2
  options : ∀ box, (Options.Site.mk (service c.number) false).prepare box (start c).2 (.object 11) =
      some ⟨.normal 11,(start c).2,[]⟩
  access : ∀ modern, Digits.Access.Walk calls (start c).2 11 c.merged (schedule c modern)
  values : Digits.Access.Read c.merged c.input
  digits : Populated c c.parts
  seen : ∀ modern fill, ∃ j t, Observed c modern fill (start c).2 (start c).1 ks j t

def verify (p : Program) := decide (p.declared = upper p.number)

structure Passed (p : Program) : Prop where
  keys : p.declared = upper p.number
  dense : Table.Done input (inputs p.number) {} {} calls (inGroup p.number)
  callbacks : ∀ c ∈ inputs p.number, Invocation p.declared c

theorem verified {p} (ok : verify p = true) : Passed p := by
  have rows : p.declared = upper p.number := of_decide_eq_true ok
  refine ⟨rows,Table.visits _ _ _ _ ?_ (groups _),?_⟩
  · cases p.number <;> decide
  intro c mem
  have same : c.number = p.number :=
    of_decide_eq_true ((Values.checked_all _ _).mp (groups p.number) _ mem)
  refine ⟨assigned c,native c,?_,walk c,(configured c).1,(configured c).2,?_⟩
  · intro box
    cases c <;> rfl
  intro modern fill
  rw [rows,← same]
  exact observed (proper _) rfl (parent c) rfl (safe _) modern fill _


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlPluralOrder
