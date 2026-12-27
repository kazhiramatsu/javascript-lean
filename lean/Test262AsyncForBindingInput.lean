import Test262AsyncForBindingFrame

/-!
Input provenance, including the exact object reference in the original
array, and the distinction between two possible abrupt exits. A throw
during the pattern never enters the body. A later throw sees the state
obtained after successful binding.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open Async (bind_some)
open Destructuring (State bind_normal_iff sequence_iff normal_bind abrupt_bind unknown_bind)

theorem payload_origin {s : State} {v : Destructuring.Value} {ref : Nat}
    (h : payload s v = some ref) :
    s.arrayMethod = .standard ∧ ∃ arr cell, v = .obj arr ∧
      Destructuring.lookup arr s.heap = some (.array [.obj ref]) ∧
      Destructuring.lookup ref s.heap = some cell ∧ plain cell = true := by
  unfold payload at h
  cases method : s.arrayMethod <;> rw [method] at h
  · cases v with
    | obj arr =>
      obtain ⟨entry,found,h⟩ := bind_some h
      cases entry with
      | array xs =>
        cases xs with
        | nil => cases h
        | cons x rest =>
          cases rest with
          | cons => cases x <;> cases h
          | nil =>
            cases x with
            | obj key =>
              obtain ⟨cell,existsCell,h⟩ := bind_some h
              cases safe : plain cell <;> rw [safe] at h
              · cases h
              · cases h
                exact ⟨rfl,arr,cell,rfl,found,existsCell,safe⟩
            | _ => cases h
      | _ => cases h
    | _ => cases h
  · cases h
  · cases h

structure Supplied (p : Program) (input : Input) : Prop where
  origin : ∃ setup entered array ready cell,
    Destructuring.Sequence Destructuring.initial (Destructuring.entryState p.loop)
      p.loop.setup setup ∧
    (headScope p).run setup = some (.ok (),entered) ∧
    (Destructuring.expression "" p.loop.argument).run entered = some (.ok (.obj array),ready) ∧
    input.data = outside ready ∧ input.data.arrayMethod = .standard ∧
    Destructuring.lookup array input.data.heap = some (.array [.obj input.ref]) ∧
    Destructuring.lookup input.ref input.data.heap = some cell ∧ plain cell = true

variable {p : Program} {helpers : Bool} {input : Input}

theorem source_input (h : initial p = some input) :
    (supply p).run (Destructuring.entryState p.loop) = some (.ok input.ref,input.data) := by
  unfold initial at h
  obtain ⟨⟨v,t⟩,eval,h⟩ := bind_some h
  cases v with
  | error => cases h
  | ok ref =>
    dsimp only at h
    split at h
    · obtain ⟨_,_,h⟩ := bind_some h
      cases h
      exact eval
    · cases h
      exact eval

theorem supplied (h : initial p = some input) : Supplied p input := by
  have supplyOK := source_input h
  unfold supply at supplyOK
  obtain ⟨_,setup,setupOK,rest⟩ := bind_normal_iff.mp supplyOK
  obtain ⟨_,scope,scopeOK,rest⟩ := bind_normal_iff.mp rest
  obtain ⟨v,ready,value,rest⟩ := bind_normal_iff.mp rest
  change (payload ready v).map (fun ref => ((Except.ok ref : Except Destructuring.Error Nat),{ ready with locals := [] })) = _ at rest
  cases seen : payload ready v with
  | none => rw [seen] at rest; cases rest
  | some ref =>
    rw [seen] at rest
    obtain ⟨standard,arr,cell,rfl,arrOK,cellOK,safe⟩ := payload_origin seen
    have eq : ((Except.ok ref : Except Destructuring.Error Nat),outside ready) =
        (.ok input.ref,input.data) := Option.some.inj rest
    have key : ref = input.ref := Except.ok.inj (congrArg Prod.fst eq)
    have state : input.data = outside ready := (congrArg Prod.snd eq).symm
    subst ref
    refine ⟨setup,scope,arr,ready,cell,sequence_iff.mp setupOK,scopeOK,value,state,?_⟩
    rw [state]
    exact ⟨standard,arrOK,cellOK,safe⟩

inductive Applied (p : Program) (helpers : Bool) (input : Input) : Exit → State → Prop where
  | bindingError :
      (Destructuring.scope p.loop).run input.data = some (.ok (),entered) →
      (Destructuring.bindValue p.loop.pattern (.obj input.ref)).run entered = some (.error e,d) →
      Applied p helpers input (.error e) d
  | bodyError :
      (Destructuring.scope p.loop).run input.data = some (.ok (),entered) →
      (Destructuring.bindValue p.loop.pattern (.obj input.ref)).run entered = some (.ok (),bound) →
      (Destructuring.runBody helpers p.loop).run bound = some (.error e,d) →
      Applied p helpers input (.error e) d
  | normal :
      (Destructuring.scope p.loop).run input.data = some (.ok (),entered) →
      (Destructuring.bindValue p.loop.pattern (.obj input.ref)).run entered = some (.ok (),bound) →
      Destructuring.Sequence (Destructuring.test helpers) (bound.push .entered) p.loop.body d →
      Applied p helpers input (.ok ()) d

theorem scope_safe {s t : State} {e : Destructuring.Error}
    (h : (Destructuring.scope p.loop).run s = some (.error e,t)) : False := by
  change (Destructuring.require (Destructuring.disjoint s p.loop.names) >>= _).run s = _ at h
  cases ok : Destructuring.disjoint s p.loop.names <;> rw [ok] at h <;> cases h

theorem applies_iff {r : Exit} {d : State} :
    (binding p helpers input.ref).run input.data = some (r,d) ↔ Applied p helpers input r d := by
  unfold binding
  constructor
  · intro h
    cases scope : (Destructuring.scope p.loop).run input.data with
    | none => rw [unknown_bind scope] at h; cases h
    | some v =>
      rcases v with ⟨result,entered⟩
      cases result with
      | error => exact False.elim (scope_safe scope)
      | ok u =>
        cases u
        rw [normal_bind scope] at h
        cases first : (Destructuring.bindValue p.loop.pattern (.obj input.ref)).run entered with
        | none => rw [unknown_bind first] at h; cases h
        | some v =>
          rcases v with ⟨outcome,bound⟩
          cases outcome with
          | error e =>
            rw [abrupt_bind first] at h
            cases h
            exact .bindingError scope first
          | ok u =>
            cases u
            rw [normal_bind first] at h
            cases r with
            | error e => exact .bodyError scope first h
            | ok u =>
              cases u
              exact .normal scope first (sequence_iff.mp h)
  · intro h
    cases h with
    | bindingError scope first => rw [normal_bind scope,abrupt_bind first]
    | bodyError scope first last => rw [normal_bind scope,normal_bind first]; exact last
    | normal scope first seq =>
      rw [normal_bind scope,normal_bind first]
      exact sequence_iff.mpr seq

end JsProof.Test262.AsyncForBinding
