import Test262TemporalOptions
import FlowTemporalInvalidMember

/-!
Capture the argument identity in the pre-call world. An ordinary bag is
allocated before the receiver gate. Shorthand is a primitive at entry and
becomes a null-prototype bag only after that gate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptionsComposition
open Objects Objects.Temporal TemporalOptions
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {strict : Bool}
  {p : TemporalOptions.Program} {sys : Machine S} {i j a : ObjectId} {x : Text}
  {k : Options.Kind} {lookup : Options.Lookup} {s err : Options.Step}
  {order : List Options.Step} {keys : List Options.Field}

open TemporalInvalidComposition (gate gate_step)

def makeBag (r : TemporalInvalid.Realm) (p : TemporalOptions.Program) (x : Text) : Code S Unit :=
  (TemporalWorld.allocate (p.request.bag r x)).bind fun _ => .done ()

theorem make_iff : Runs sys (makeBag r p x) w () u ↔ u = w.push (p.request.bag r x) none := by
  rw [makeBag,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,alloc,done⟩
    cases done
    exact (TemporalWorld.allocate_iff.mp alloc).2.symm
  · rintro rfl; exact ⟨_,_,TemporalWorld.allocate_iff.mpr ⟨rfl,rfl⟩,.done⟩

def entry (r : TemporalInvalid.Realm) (p : TemporalOptions.Program) (i j : ObjectId) (x : Text) :
    Code S Unit :=
  .read fun w =>
    let check := gate p.site (p.receiver i j) (args p w i j x)
    if p.request.style = .shorthand then seq check (makeBag r p x)
    else seq (makeBag r p x) check

theorem entry_iff : Runs sys (entry r p i j x) w () u ↔
    TemporalInvalid.Enters p.site (atEntry w u p.request) (p.receiver i j) (args p w i j x) ∧
    w.heap.node w.heap.nodes.length = none ∧ u = w.push (p.request.bag r x) none := by
  have fresh := (World.push_state w (p.request.bag r x) none).1
  rw [entry,Runs.read_iff,atEntry]
  dsimp only
  by_cases short : p.request.style = .shorthand
  · rw [ite_eq_left short,ite_eq_left short,gate_step,make_iff]
    exact ⟨fun h => ⟨h.1,fresh,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  · rw [ite_eq_right short,ite_eq_right short,seq_iff]
    constructor
    · rintro ⟨_,made,done⟩
      obtain ⟨hit,rfl⟩ := TemporalInvalidComposition.gate_iff.mp done
      exact ⟨hit,fresh,make_iff.mp made⟩
    · rintro ⟨hit,_,made⟩
      exact ⟨_,make_iff.mpr made,TemporalInvalidComposition.gate_iff.mpr ⟨hit,rfl⟩⟩

theorem entry_order (ran : Trace (entry r p i j x) w () u) :
    (p.request.style = .shorthand → atEntry w u p.request = w ∧
      argument p w x = .primitive (.text x) ∧ (p.request.bag r x).prototype = none) ∧
    (p.request.style ≠ .shorthand → atEntry w u p.request = u ∧
      argument p w x = .object w.heap.nodes.length ∧
      u.heap.node w.heap.nodes.length = some (p.request.bag r x)) := by
  obtain ⟨_,_,rfl⟩ := entry_iff.mp (trace_iff.mp ran)
  constructor
  · intro h
    rw [atEntry,argument,Request.parent,Request.proto,ite_eq_left h,ite_eq_left h,ite_eq_left h]
    exact ⟨rfl,rfl,rfl⟩
  · intro h
    rw [atEntry,argument,ite_eq_right h,ite_eq_right h]
    exact ⟨rfl,rfl,(World.push_state _ _ _).2.1⟩

end JsProof.Test262.TemporalOptionsComposition
