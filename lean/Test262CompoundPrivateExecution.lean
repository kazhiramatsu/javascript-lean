import Test262CompoundPrivateOperation

/-!
Connect the class-level evaluation to the common assignment machine
for all primitive choices. If a forbidden RHS would be demanded,
evaluation cannot succeed. This includes the setter-flag tests.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary)
open Classes (Memory Address Slot)

variable {p : Program} {h t : HeapState} {a : Address} {old : V}
  {rhs : Datum} {result : ResultKind} {out : Outcome Memory V}

theorem applied {op : Operator}
    (computed : operation t a old rhs op = some result)
    (stored : store p t a result = some out) (possible : Datum) :
    Objects.Compound.Updated (p.actions a possible) op t a old (.primitive rhs) out := by
  have written := store_all stored possible
  cases op with
  | binary b =>
    refine .normal (x := result.select possible) (t := t) ?_ written
    change binary t a b old (.primitive rhs) = some result at computed
    dsimp only [Program.actions]
    rw [computed]; rfl
  | _ => cases computed; exact written

theorem read_ref (got : read h a = some (.normal old,t)) :
    get h a = some (.normal (a,old),t) := by
  rw [get,got]; rfl

theorem executed (ok : p.evaluate a h = some out) (possible : Datum) :
    Objects.Compound.Executes (p.actions a possible) p.op h out := by
  rw [Program.evaluate] at ok
  obtain ⟨⟨status,u⟩,hit,next⟩ := unpack ok
  cases status with
  | typeError | throwValue => cases next
  | normal value =>
    refine .normal (x := a) (t := h) rfl (.normal (read_ref hit) ?_)
    change (if p.op.skip value then _ else _) = _ at next
    split at next
    next short => cases next; exact .short short
    next no =>
      cases arg : p.arg with
      | forbidden => rw [arg] at next; cases next
      | literal d =>
        rw [arg] at next
        obtain ⟨result,computed,stored⟩ := unpack next
        refine .eval (Bool.eq_false_iff.mpr no)
          (.normal (x := .primitive d) (t := u) ?_ (applied computed stored possible))
        change some (p.arg.eval u) = _
        rw [arg]; rfl

theorem all_results (ok : p.evaluate a h = some out) :
    ∀ possible, Objects.Compound.run (p.actions a possible) p.op h = some out :=
  fun possible => Objects.Compound.run_iff.mpr (executed ok possible)

theorem forbidden_skipped {message : Text}
    (code : p.arg = .forbidden message) (ok : p.evaluate a h = some out) :
    ∃ value t, read h a = some (.normal value,t) ∧ p.op.skip value = true ∧
      out = (.normal value,t) := by
  rw [Program.evaluate] at ok
  obtain ⟨⟨status,u⟩,hit,next⟩ := unpack ok
  cases status with
  | typeError | throwValue => cases next
  | normal value =>
    change (if p.op.skip value then _ else _) = _ at next
    split at next
    next short => cases next; exact ⟨_,_,hit,short,rfl⟩
    next no => rw [code] at next; cases next

theorem saved {arg : Datum} {value : V}
    (code : p.arg = .literal arg) (no : p.op.skip old = false)
    (get : read h a = some (.normal old,t))
    (ok : p.evaluate a h = some (.normal value,w)) :
    ∃ d, operation t a old arg p.op = some (.known d) ∧ value = .primitive d ∧
      write p.member t a (.primitive d) = some (.normal (),w) := by
  rw [Program.evaluate,get] at ok
  dsimp only [bind,Option.bind] at ok
  rw [no,code] at ok
  change (do
    let op ← operation t a old arg p.op
    store p t a op) = _ at ok
  obtain ⟨choice,applied,stored⟩ := unpack ok
  cases choice with
  | arbitrary =>
    have wrong := (erased_result stored).2.1
    cases wrong
  | known d =>
    have step := store_all stored d
    cases step with
    | normal set result =>
      cases result
      exact ⟨_,applied,rfl,set⟩
end JsProof.Test262.CompoundPrivate
