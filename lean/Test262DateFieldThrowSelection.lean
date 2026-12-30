import Test262DateFieldThrowRealm

/-! The UTC call uses Function.prototype.apply with the original null
thisArg. The dense apply rule proves the length and ascending reads. The
constructor dispatches directly, before allocation or local-time lookup. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
namespace JsProof.Test262.DateFieldThrow
open Objects Dates
open Dates.Parameter (Site)
open GeneratorMeta (key V)
open FunctionDispatch

def admissible (ts : List Term) := ts.all Term.small && decide (ts.length < 7)

variable {ts : List Term}

theorem count (h : admissible ts = true) : (inputs ts).length ≤ 7 := by
  rw [inputs,List.length_append,List.length_map]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem prior (p : Program) (log : Log) (ok : admissible ts = true) :
    Parameter.Raised (ops p) 0 (initial ts log) p.site (inputs ts)
      (scalar p.numericThrow) (post p ts log) := by
  have first := throws_first p ts log (some .number) rfl
  have pre := before (ops p) 0 (initial ts log) (Bool.and_eq_true_iff.mp ok).1
  have used := count ok
  cases site : p.site with
  | utc => exact Parameter.fields rfl used pre first
  | create =>
    cases ts with
    | nil => exact Parameter.one rfl (throws_first p [] log none rfl)
    | cons x xs =>
      have many : Parameter.single .create (inputs (x::xs)) = none := by
        cases xs <;> rfl
      exact Parameter.fields many used pre first

def enabled (_ : Memory) (i : ObjectId) := decide (i = 9)

def invoke (p : Program) : Invoke Log := fun h i self vs =>
  if i = 9 ∧ self = .primitive .null
  then Parameter.early (ops p) 0 ⟨h,fun _ => none⟩ .utc vs else none

def execute (p : Program) (ts : List Term) (log : Log) : Option (Outcome Log V) :=
  let w := initial ts log
  match p.site with
  | .create => Parameter.early (ops p) 0 w .create (inputs ts)
  | .utc => FunctionDispatch.run enabled
    (Effects.provide (ArrayCallback.Dense.base inert) (inputs ts).length)
    (invoke p) w.heap (.primitive .null) (.apply (.object listId)) (.object 9)

theorem forwarded (p : Program) (log : Log) (ok : admissible ts = true) :
    execute p ts log =
    Parameter.early (ops p) 0 (initial ts log) p.site (inputs ts) := by
  unfold execute
  cases site : p.site with
  | create => rfl
  | utc =>
    have small := Nat.le_trans (count ok) (by decide : 7 ≤ Arrays.maxLength)
    have node : (initial ts log).heap.node listId = some (row ts) := rfl
    exact DenseApply.forwarded inert (invoke p) (.primitive .null)
      (enabled:=enabled) (fn:=9) rfl node small

theorem executed (p : Program) (log : Log) (ok : admissible ts = true) :
    execute p ts log = some (.throwValue (scalar p.numericThrow),post p ts log) :=
  (forwarded p log ok).trans (Parameter.raised_iff.mpr (prior p log ok))

end JsProof.Test262.DateFieldThrow
