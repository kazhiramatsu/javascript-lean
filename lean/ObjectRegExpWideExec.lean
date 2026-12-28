import ObjectRegExpWide

/-! The upper-bound test only avoids matching work. In particular
lastIndex is still read and converted before learning there is no hit. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpWide
open Values (Text Number)
open RegExpUnit (Ops)
open RegExpExec (lastKey)
open RegExpCore (AnswerId)
open Outcome (after)

variable {S : Type}

def search (ops : Ops S) (p : Rule) (s : Text) (i : ObjectId) (n : Number) (h : Heap S) :=
  let r := p.fast s n
  if RegExpUnicode.forward r then RegExpNames.publish ops p.program s i r h else none

def run (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  if RegExpUnicode.allowed p.program.code s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (search ops p s i)
  else none

variable {ops : Ops S} {p : Rule} {h : Heap S} {i : ObjectId} {s : Text}

theorem search_eq : search ops p s i n h = RegExpNames.search ops p.program s i n h := by
  rw [search,fast_eq,RegExpNames.search]

theorem run_iff :
    run ops p h i s = some out ↔ RegExpNames.Executed ops p.program h i s out := by
  rw [run,RegExpNames.Executed]
  split
  next ok =>
    rw [and_iff_right ok]
    refine Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => ?_
    rw [search_eq]
    exact RegExpNames.search_iff (show 0 < Arrays.maxLength by decide)
  next no =>
    constructor
    · intro ok;cases ok
    · exact fun hit => False.elim (no hit.1)

theorem agrees : run ops p h i s = RegExpNames.run ops p.program h i s := by
  cases fast : run ops p h i s with
  | some result => exact (RegExpNames.run_iff.mpr (run_iff.mp fast)).symm
  | none =>
    cases plain : RegExpNames.run ops p.program h i s with
    | none => rfl
    | some result =>
      have hit := run_iff.mpr (RegExpNames.run_iff.mp plain)
      rw [fast] at hit
      cases hit

end JsProof.Objects.RegExpWide
