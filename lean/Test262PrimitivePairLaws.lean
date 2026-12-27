import Test262PrimitivePair

/-! Prove the two-attempt reduction against the generic ordinary and
exotic conversion relations. Reuse it at either hint. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitivePair
open Objects Conversion
open Values (Text)

theorem no_exotic (installed : Ready p h) :
    (ops p).get h 1 (.symbol Symbols.Constant.toPrimitive.id) = some (.normal .undef,h) :=
  get_iff.mp ⟨_,.parent installed.receiver rfl rfl (.missing installed.root rfl rfl),.absent⟩

theorem own (installed : Ready p h) (k : Hint) :
    (ops p).get h 1 k.first = some (.normal (supplied p k),h) := by
  apply get_iff.mp
  exact ⟨_,.own (d:=.fresh (supplied p k)) installed.receiver (by cases k <;> rfl),.data⟩

theorem attempt (installed : Ready p h) (k : Hint) :
    Attempts (ops p) h 1 k.first (trial p h k) := by
  have get := own installed k
  rw [supplied] at get
  rw [trial]
  cases hit : p.atHint k with
  | none =>
    rw [hit] at get
    exact .skipped get rfl
  | some m =>
    rw [hit] at get
    change (ops p).get h 1 k.first = some (.normal (.object (fn k)),h) at get
    have id : resolve (.object (fn k)) = some k := by cases k <;> rfl
    have yes : callable p h (.object (fn k)) = true := by rw [callable,id,Option.bind_some,hit];rfl
    have done : call p h (.object (fn k)) (.object 1) [] = some (invoke h k m) := by
      change (resolve (.object (fn k))).bind (fun j =>
        (p.atHint j).bind (fun x => some (invoke h j x))) = _
      rw [id,Option.bind_some,hit]
      rfl
    exact .called get yes done

theorem order (installed : Ready p h) (k : Hint) :
    Ordinary (ops p) h 1 k (run p h k) := by
  have first := attempt installed k
  have second := attempt (first_frame installed k) (other k)
  rw [show (other k).first = k.second from by cases k <;> rfl] at second
  rw [run]
  generalize trial p h k = one at first second ⊢
  obtain ⟨c,t⟩ := one
  cases c with
  | typeError => exact .typeError first
  | throwValue => exact .thrown first
  | normal v =>
    cases v with
    | none => exact .fallback first second
    | some => exact .immediate first

theorem converts (installed : Ready p h) (k : Hint) :
    Exotic.Converts (ops p) Symbols.Constant.toPrimitive.id h (some k) (.object 1) (run p h k) :=
  Exotic.FromObject.fallback (no_exotic installed) rfl (order installed k)

theorem exact_run (installed : Ready p h) (k : Hint) :
    Exotic.run (ops p) Symbols.Constant.toPrimitive.id h (some k) (.object 1) = some (run p h k) :=
  Exotic.run_iff.mpr (converts installed k)

theorem deterministic (installed : Ready p h)
    (proof : Exotic.Converts (ops p) Symbols.Constant.toPrimitive.id h (some k) (.object 1) out) :
    out = run p h k := proof.unique (converts installed k)

theorem skipped (skip : p.atHint k = none) (h : World) :
    run p h k = finish (trial p h (other k)) := by
  rw [run,trial,skip]

theorem returned (first : p.atHint k = some ⟨s,.value d⟩) (h : World) :
    run p h k = (.normal (.primitive d),note h k ⟨s,.value d⟩) := by
  rw [run,trial,first];rfl

theorem raised (first : p.atHint k = some ⟨s,.harness⟩) (h : World) :
    run p h k = invoke h k ⟨s,.harness⟩ := by
  rw [run,trial,first];rfl

theorem fallback (first : p.atHint k = some ⟨s,.object⟩) (h : World) :
    run p h k = finish (trial p (invoke h k ⟨s,.object⟩).2 (other k)) := by
  rw [run,trial,first];rfl

theorem exhausted (first : p.atHint k = some ⟨s,.object⟩)
    (second : p.atHint (other k) = some ⟨t,.object⟩) (h : World) :
    (run p h k).1 = .typeError ∧
    (run p h k).2.extra = ⟨(h.extra.text ++ s) ++ t,other k :: k :: h.extra.called⟩ := by
  rw [fallback first,trial,second]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.PrimitivePair
