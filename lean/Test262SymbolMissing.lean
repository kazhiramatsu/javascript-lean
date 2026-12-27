import Test262SymbolWrite

/-! Ordinary [[Get]] and [[Set]] on a fresh symbol wrapper. The side
condition covers the entire standard Object.prototype key set, including
the Annex B names. Its descriptors need not be part of the projection. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolMissing
open Objects SymbolPrototype

def reserved : List Key :=
  ["constructor","__defineGetter__","__defineSetter__","__lookupGetter__","__lookupSetter__",
    "__proto__","toString","toLocaleString","valueOf","isPrototypeOf","hasOwnProperty",
    "propertyIsEnumerable"].map PrimitiveHome.key

def free (k : Key) : Bool :=
  (prototype.own k).isNone && !reserved.any (fun x => decide (k = x))

def Eligible (k : Key) : Prop := prototype.own k = none ∧ k ∉ reserved

private theorem excludes {k : Key} {keys : List Key}
    (ok : keys.any (fun x => decide (k = x)) = false) : k ∉ keys := by
  induction keys with
  | nil => intro h;cases h
  | cons x xs ih =>
    rw [List.any_cons,Bool.or_eq_false_iff] at ok
    intro h
    cases h with
    | head => exact of_decide_eq_false ok.1 rfl
    | tail _ h => exact ih ok.2 h

theorem eligible (ok : free k = true) : Eligible k := by
  rw [free,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨Option.isNone_iff_eq_none.mp ok.1,excludes ok.2⟩

structure Compatible (o : Object) : Prop where
  terminal : o.prototype = none
  keys : ∀ k d, o.own k = some d → k ∈ reserved

theorem missing {h : Heap S} {root : Object} (box : h.node wrapperId = some wrapper)
    (proto : h.node protoId = some prototype)
    (atRoot : h.node (PrimitiveHome.address .current .objectProto) = some root)
    (standard : Compatible root) (fresh : Eligible k) :
    Search h wrapperId k 3 none := by
  refine .parent box rfl rfl (.parent proto fresh.1 rfl (.missing atRoot ?_ standard.terminal))
  cases hit : root.own k with
  | none => rfl
  | some d => exact False.elim (fresh.2 (standard.keys k d hit))

theorem projected (i : SymbolId) (fresh : Eligible k) :
    Search (withBox i) wrapperId k 3 none := by
  apply missing (root := {}) rfl rfl rfl _ fresh
  exact ⟨rfl,fun _ _ h => by cases h⟩

theorem absent (call : Calls Slots) (i : SymbolId) (fresh : Eligible k) :
    Get call (withBox i) wrapperId k (.symbol i) 3 (.normal .undef,withBox i) :=
  ⟨_,projected i fresh,.absent⟩

theorem denied (call : Calls Slots) (i : SymbolId) (fresh : Eligible k) (rhs : Objects.Value) :
    Objects.Set call (withBox i) wrapperId k rhs (.symbol i) 3 (.normal false,withBox i) :=
  ⟨_,projected i fresh,.absent .symbol⟩

def assignment (strict : Bool) (call : Calls Slots) (i : SymbolId) (k : Key) (rhs : Objects.Value) :=
  if strict then strictSet call (withBox i) wrapperId k rhs (.symbol i) 3
  else (Objects.set call (withBox i) wrapperId k rhs (.symbol i) 3).map (Outcome.map fun _ => rhs)

theorem preserves (strict : Bool) (call : Calls Slots) (i : SymbolId)
    (fresh : Eligible k) (rhs : Objects.Value) :
    assignment strict call i k rhs = some (SymbolWrite.completion strict rhs,withBox i) := by
  cases strict with
  | false =>
    rw [assignment,ite_eq_right (by decide),set_iff.mp (denied call i fresh rhs)];rfl
  | true =>
    rw [assignment,ite_eq_left rfl,strictSet,set_iff.mp (denied call i fresh rhs)];rfl

theorem after_write (strict : Bool) (call : Calls Slots) (i : SymbolId) (fresh : Eligible k)
    (ok : assignment strict call i k rhs = some (out,t)) :
    Get call t wrapperId k (.symbol i) 3 (.normal .undef,t) := by
  rw [preserves strict call i fresh rhs] at ok
  cases ok
  exact absent call i fresh

theorem boxed (call : Calls Slots) (i : SymbolId) (fresh : Eligible k) (rhs : Objects.Value) :
    ∃ h, Objects.Set call (withBox i) wrapperId k rhs (.object wrapperId) 3 (.normal true,h) ∧
      Get call h wrapperId k (.object wrapperId) 1 (.normal rhs,h) := by
  have node : (withBox i).node wrapperId = some wrapper := rfl
  exact ⟨_,⟨_,projected i fresh,.absent (.create node rfl rfl)⟩,
    ⟨_,.own (Heap.node_setNode node _) (Object.own_put _ _ _),.data⟩⟩

end JsProof.Test262.SymbolMissing
