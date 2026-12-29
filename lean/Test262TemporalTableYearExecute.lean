import Test262TemporalTableYearGlobals

/-!
The initializer creates a fresh ordinary table and defines each value
as its own data property. Each iterator value must be an actual row of
that table. SameValue compares the inherited getter result with the value
read from the current global binding.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Years
open Objects Objects.Temporal
open TemporalMonth (Realm decimal)
open Enumerate.Indexed (Earlier increasing)
open TopLevel (Env)
variable {S : Type} {p : Program} {w : World S} {r : Realm}

def Init (a : Row) (h t : Heap S) :=
  (Values.Number.ofNat a.days).finiteUnits = some (false,a.days * 2^1074) ∧ t = h

def table (r : Realm) (xs : List Row) := source r Row.year Row.value xs

theorem build (w : World S) (r : Realm) (xs done : List Row) {lo : Nat}
    (prev : Earlier Row.year lo done) (inc : increasing Row.year lo xs = true)
    (safe : ∀ a ∈ xs, a.days ≤ 2^53) :
    Literal.Fields Init w.heap.nodes.length Row.year Row.value xs
      (w.push (table r done) none).heap (w.push (table r (done ++ xs)) none).heap := by
  induction xs generalizing done lo with
  | nil => rw [List.append_nil]; exact .done
  | cons a xs ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at inc
    have rest := ih (done ++ [a]) (prev.step (x:=a) inc.1.1) inc.2
      (fun row mem => safe row (.tail _ mem))
    rw [List.append_assoc] at rest
    exact .step ⟨Values.Number.natural_exact (safe a (.head _)),rfl⟩
      (Literal.install (x:=a) r w Row.value [] prev inc.1.1 inc.1.2) rest

def Observe (strict : Bool) (r : Realm) (p : Program) : Body S :=
  fun name val env w out t =>
    ∃ a ∈ p.rows, ∃ i before after, name = decimal a.year ∧ val = a.value ∧
      Head strict a env out ∧ Binding strict p a out i before after ∧
      Construct strict r p a.year w i t ∧
      Read r p t i (p.calendar.read a.year .days) ∧ Assertion p a val name (label p name)

def rule (strict : Bool) (r : Realm) (id : ObjectId) (ok : Valid p) :
    Rule r (Observe (S:=S) strict r p) where
  ready := fun _ kv => ∃ a ∈ p.rows, kv = (decimal a.year,a.value)
  inv := fun env w => Live r p w ∧ Vars p id env
  keep := fun h _ => h
  extend := fun h e => ⟨h.1.keep e,h.2⟩
  advance := by
    rintro env w name val _ ⟨live,vars⟩ ⟨a,mem,eq⟩
    cases eq
    obtain ⟨out,bound,state⟩ := head strict vars a
    obtain ⟨i,t,made⟩ := construct strict live
      (Enumerate.Indexed.within ok.order mem).2 (ok.each a mem).1
    obtain ⟨u,v,entered⟩ := binding state bound i
    exact ⟨out,t,⟨a,mem,i,u,v,rfl,rfl,bound,entered,made,read live made,assertion ok mem _⟩,
      made.preserved,live.keep made.preserved,state⟩

end JsProof.Test262.TemporalTable.Years
