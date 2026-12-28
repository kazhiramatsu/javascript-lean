import Test262IteratorBooleanCalls

/-!
Two isolated calls on primitives. In this grammar no temporary
wrapper, returned array or function argument can escape the assertion.
The array comparison against [] reads length and visits no elements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBoolean
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open Assign (lengthKey)
open KeyedTable.Read (Reader take word datum)
open IteratorCopy.Read (endAssertion)
open IteratorCells (Memory State)
open IteratorCells.Read (value)

def Answer.matches (a : Answer) (v : V) (h : Memory) : Bool :=
  match a,v with
  | .same expected,.primitive d => decide (d = expected)
  | .empty,.object i => decide (Indexed.read h i lengthKey = some (ArrayFrom.index 0))
  | _,_ => false

theorem empty_observed {v h} (hit : Answer.empty.matches v h = true) :
    ∃ i, v = .object i ∧ Get call h i lengthKey (.object i) h.nodes.length
      (.normal (ArrayFrom.index 0),h) := by
  cases v with
  | object i => exact ⟨_,rfl,Indexed.get_data (of_decide_eq_true hit) _⟩
  | _ => cases hit

def Case.run (c : Case) : Option ResultValue := do
  let (.normal v,h) ← c.invoke | none
  guard (!h.extra.bad && c.result.matches v h)
  return (.normal v,h)

def Checked (c : Case) (out : ResultValue) : Prop :=
  Executed c out ∧ ∃ v, out.1 = .normal v ∧ out.2.extra.bad = false ∧
    c.result.matches v out.2 = true

theorem checked_iff {c : Case} {out} : c.run = some out ↔ Checked c out := by
  constructor
  · intro ok
    obtain ⟨⟨r,h⟩,hit,rest⟩ := unpack ok
    cases r with
    | normal v =>
      obtain ⟨_,valid,eq⟩ := unpack rest
      cases eq
      have both : (!h.extra.bad && c.result.matches v h) = true := guarded valid
      rw [Bool.and_eq_true,Bool.not_eq_true'] at both
      exact ⟨invoked.mp hit,_,rfl,both.1,both.2⟩
    | _ => cases rest
  · rcases out with ⟨r,h⟩
    rintro ⟨exec,v,eq,bad,valid⟩
    change r = _ at eq
    change h.extra.bad = _ at bad
    change c.result.matches v h = _ at valid
    subst r
    rw [Case.run,invoked.mpr exec]
    change ((guard (!h.extra.bad && c.result.matches v h) : Option Unit) >>= fun _ =>
        some (Objects.Completion.normal v,h)) = _
    rw [bad,valid]
    rfl

abbrev Pair := ResultValue × ResultValue

def Program.run (p : Program) : Option Pair := do
  let left ← p.first.run
  let right ← p.last.run
  return (left,right)

def Complete (z : Pair) (p : Program) : Prop :=
  Checked p.first z.1 ∧ Checked p.last z.2

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) : Prop :=
  p.helper = helpers ∧ ∃ z, Complete z p

variable {helpers : Bool} {p : Program} {z : Pair}

theorem run_iff : p.run = some z ↔ Complete z p := by
  constructor
  · intro ok
    obtain ⟨_,left,rest⟩ := unpack ok
    obtain ⟨_,right,eq⟩ := unpack rest
    cases eq
    exact ⟨checked_iff.mp left,checked_iff.mp right⟩
  · rintro ⟨left,right⟩
    exact repack (checked_iff.mpr left) (repack (checked_iff.mpr right) rfl)

theorem Complete.unique {w} (one : Complete z p) (two : Complete w p) : z = w :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok
    | some t => exact ⟨helper,t,run_iff.mp ran⟩
  · rintro ⟨helper,t,done⟩
    exact ⟨helper,by rw [run_iff.mpr done];rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.IteratorBoolean
