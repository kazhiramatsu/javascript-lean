import Test262DataViewByteAccess

/-! The source view and a byte-wide Uint8Array alias use the same
capacity witness. Every recorded access is inside its live buffer.
Only a completed setter extends the reverse chronological write log. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewBytes
open Objects DataViews
open DataViewRange (State)

def InBounds (s : State) (a : Access) : Prop :=
  ∃ capacity, s.observe a.buffer = .live capacity ∧
    a.position + a.op.format.width ≤ capacity

theorem alias_bounds {s : State} {nm : String} {i : Nat} {a : Access}
    (ok : s.byte nm i = some a) : a.op.write = false ∧ InBounds s a := by
  rw [State.byte] at ok
  obtain ⟨id,_,rest⟩ := Assign.bind_some_iff.mp ok
  cases eq : TypedArrays.validate s.heap.slots s.observe (.object id) with
  | typeError | throwValue => rw [eq] at rest;cases rest
  | normal w =>
    rw [eq] at rest
    obtain ⟨_,guarded,remaining⟩ := Assign.bind_some_iff.mp rest
    have typed : w.view.element = .uint8 := by
      by_cases yes : w.view.element = .uint8
      · exact yes
      · rw [guard,ite_eq_right yes] at guarded
        cases guarded
    obtain ⟨n,count,remaining⟩ := Assign.bind_some_iff.mp remaining
    obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp remaining
    have within : i < n := by
      by_cases yes : i < n
      · exact yes
      · rw [guard,ite_eq_right yes] at valid
        cases valid
    cases done
    obtain ⟨obj,v,cap,_,_,live,fits,rfl⟩ := TypedArrays.accepted_iff.mp eq
    have lim := TypedArrays.bytes_in_bounds (i:=obj) fits
    rw [TypedArrays.Witness.byteLength,count,typed] at lim
    change v.offset + n*1 ≤ cap at lim
    rw [Nat.mul_one] at lim
    refine ⟨rfl,cap,live,?_⟩
    change v.offset+i+1 ≤ cap
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left within v.offset) lim

def Event.commit (e : Event) (prior : History) : History :=
  match e with
  | .wrote _ w => w::prior
  | _ => prior

def Event.Valid (s : State) (prior : History) : Event → Prop
  | .read a v => InBounds s a ∧ a.op.write = false ∧ inspect a.span a.op.format prior = some v
  | .wrote a w => InBounds s a ∧ a.update = some w
  | _ => True

variable {h t : World} {e : Event} {src : Source}

theorem Observed.effects (ok : Observed h src e t) :
    t.writes = e.commit h.writes ∧ e.Valid t.scope h.writes := by
  cases ok with
  | call _ ready result =>
    cases result with
    | failed => exact ⟨rfl,True.intro⟩
    | read readOnly seen =>
      obtain ⟨same,cap,live,safe⟩ := ready.safe
      rw [← same] at safe
      exact ⟨rfl,⟨cap,live,safe⟩,readOnly,seen⟩
    | wrote stored =>
      obtain ⟨same,cap,live,safe⟩ := ready.safe
      rw [← same] at safe
      exact ⟨rfl,⟨cap,live,safe⟩,stored⟩
  | alias found seen =>
    obtain ⟨readOnly,safe⟩ := alias_bounds found
    exact ⟨rfl,safe,readOnly,seen⟩
  | getter | invalid | localRef => exact ⟨rfl,True.intro⟩

theorem Observed.no_write (ok : Observed h src (.failed reason) t) :
    t.writes = h.writes := ok.effects.1

theorem Observed.store {a : Access} {w : Update} (ok : Observed h src (.wrote a w) t) :
    InBounds t.scope a ∧ w.Valid ∧
    Stores a.span w.word (replay Update.word h.writes) (replay Update.word t.writes) := by
  obtain ⟨written,safe,updated⟩ := ok.effects
  obtain ⟨_,same,_,valid,_⟩ := Access.updated updated
  rw [written,← same]
  exact ⟨safe,valid,recorded ..⟩

end JsProof.Test262.DataViewBytes
