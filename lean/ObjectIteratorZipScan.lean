import ObjectIteratorZipRow

/-!
Bidirectional correspondence between one recursive pass and the
ordered rules for all three modes. Exhaustion and abrupt completion
are distinct from an unsupported operation of the underlying hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

variable {ops : Hooks S} {mode : Mode} {rs : List Lane} {before : Row} {h : Heap S}
  {out other : Result S}

theorem Scanned.run (u : Scanned ops mode rs before h out) :
    scan ops mode rs before h = some out := by
  induction u with
  | endOfRow => rfl
  | padding _ ih => rw [scan,ite_eq_left rfl]; exact ih
  | item m _ ih => rw [scan,m.run]; exact ih
  | failed m c => rw [scan,m.run]; exact c.run
  | shortest m c => rw [scan,m.run]; exact c.run
  | strictHead m b c =>
    rw [scan,m.run]
    dsimp only [bind,Option.bind]
    rw [ite_eq_left b]
    exact c.run
  | strictTail m b c =>
    rw [scan,m.run]
    dsimp only [bind,Option.bind]
    rw [b]
    exact c.run
  | last m b =>
    rw [scan,m.run]
    dsimp only [bind,Option.bind]
    rw [ite_eq_left b]
  | longest m b _ ih =>
    rw [scan,m.run]
    dsimp only [bind,Option.bind]
    rw [b]
    exact ih

theorem scan_iff :
    scan ops mode rs before h = some out ↔ Scanned ops mode rs before h out := by
  refine ⟨?_,Scanned.run⟩
  induction rs generalizing h mode before with
  | nil => intro eq; cases eq; exact .endOfRow
  | cons lane rs ih =>
    obtain ⟨recOpt,pad⟩ := lane
    cases recOpt with
    | none =>
      rw [scan]
      cases mode with
      | longest => rw [ite_eq_left rfl]; exact fun ok => .padding (ih ok)
      | _ => intro bad; cases bad
    | some r =>
      rw [scan]
      cases next : step ops true r h with
      | none => intro bad; cases bad
      | some pair =>
        obtain ⟨m,t⟩ := pair
        have moved := step_iff.mp next
        cases m with
        | item _ => exact fun ok => .item moved (ih ok)
        | failed _ _ => exact fun ok => .failed moved (closeAll_iff.mp ok)
        | exhausted =>
          cases mode with
          | shortest => exact fun ok => .shortest moved (closeAll_iff.mp ok)
          | strict =>
            dsimp only [bind,Option.bind]
            cases first : before.lanes.isEmpty with
            | true => exact fun ok => .strictHead moved first (probe_iff.mp ok)
            | false => exact fun ok => .strictTail moved first (closeAll_iff.mp ok)
          | longest =>
            dsimp only [bind,Option.bind]
            cases stop : (others before rs).isEmpty with
            | true => intro eq; cases eq; exact .last moved stop
            | false => exact fun ok => .longest moved stop (ih ok)

theorem Scanned.unique (a : Scanned ops mode rs before h out)
    (b : Scanned ops mode rs before h other) : out = other :=
  Option.some.inj (a.run.symm.trans b.run)

end JsProof.Objects.Iteration.Zip
