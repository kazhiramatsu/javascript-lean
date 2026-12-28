import Test262ComputedAccessStore

/-!
The accepted fast path has exact OrdinaryGet and OrdinarySet derivations at the actual receiver. Search starts at that receiver, even when the matching descriptor is inherited.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAccess
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open JsProof.Test262.Runtime (Tokens Lexeme)

/-- Restrict the trace to an actual accessor installed by this declaration.
    Other keys, missing descriptors and unsupported calls do not pass. -/
def Layout.accessor (f : Layout) (setter : Bool) (id : ObjectId) : Objects.Found :=
  ⟨f.owner,if setter then .accessor none (some id) f.ctor.isNone true
           else .accessor (some id) none f.ctor.isNone true⟩

def candidate (setter : Bool) : Descriptor → Option ObjectId
  | .accessor g s .. => if setter then s else g
  | _ => none

def selected (f : Layout) (h : Store) (self : ObjectId) (k : Key)
    (setter : Bool) (code : Code) : Option ObjectId := do
  let some hit ← Objects.search h self k h.nodes.length | none
  let id ← candidate setter hit.descriptor
  if hit = f.accessor setter id ∧ Classes.lookup id h.extra.closures = some code then
    some id
  else none

def Selected (f : Layout) (h : Store) (self : ObjectId) (k : Key)
    (setter : Bool) (code : Code) (id : ObjectId) : Prop :=
  Objects.Search h self k h.nodes.length (some (f.accessor setter id)) ∧
    Classes.lookup id h.extra.closures = some code

theorem selected_iff {f h self k setter code id} :
    selected f h self k setter code = some id ↔ Selected f h self k setter code id := by
  constructor
  · intro ok
    rw [selected] at ok
    cases found : Objects.search h self k h.nodes.length with
    | none => rw [found] at ok; cases ok
    | some x =>
      cases x with
      | none => rw [found] at ok; cases ok
      | some hit =>
        simp only [found,Option.bind_eq_bind,Option.bind_some] at ok
        cases chosen : candidate setter hit.descriptor with
        | none => rw [chosen] at ok; cases ok
        | some closure =>
          simp only [chosen,Option.bind_some] at ok
          split at ok
          · rename_i yes
            cases ok
            rw [yes.1] at found
            exact ⟨Objects.search_iff.mpr found,yes.2⟩
          · cases ok
  · rintro ⟨found,bound⟩
    have choose : candidate setter (f.accessor setter id).descriptor = some id := by
      cases setter <;> rfl
    simp only [selected,found.run,Option.bind_eq_bind,Option.bind_some,choose]
    rw [ite_eq_left ⟨trivial,bound⟩]

theorem Selected.getter {f h self k v id}
    (ok : Selected f h self k false (.read v) id) :
    Objects.Get invoke h self k (.object self) h.nodes.length
      (.normal (value v),push h id (.object self) []) := by
  have read : Objects.Read invoke h (.object self)
      (some (f.accessor false id).descriptor) (invoke id (.object self) [] h) := .getter
  have hit : invoke id (.object self) [] h = (.normal (value v),push h id (.object self) []) := by
    unfold invoke
    rw [ok.2]
  rw [hit] at read
  exact ⟨_,ok.1,read⟩

theorem Selected.setter {f h self k id}
    (ok : Selected f h self k true .touch id) (v : Objects.Value) :
    Objects.Set invoke h self k v (.object self) h.nodes.length
      (.normal true,touched h id (.object self) v) := by
  have write : Objects.Write invoke h k v (.object self)
      (some (f.accessor true id).descriptor)
      (Objects.Outcome.map (fun _ => true) (invoke id (.object self) [v] h)) := .setter
  have hit : invoke id (.object self) [v] h = (.normal .undef,touched h id (.object self) v) := by
    unfold invoke
    rw [ok.2]
  rw [hit] at write
  exact ⟨_,ok.1,write⟩

theorem Selected.excludes_error {f h self k setter code id}
    (ok : Selected f h self k setter code id)
    (live : code = .touch ∨ ∃ v, code = .read v) (msg : Text) :
    Classes.lookup id h.extra.closures ≠ some (.unreachable msg) := by
  rw [ok.2]
  rcases live with rfl | ⟨v,rfl⟩ <;> intro eq <;> cases eq

theorem setter_effect (h : Store) (id self : ObjectId) (arg : Objects.Value) :
    let next := touched h id (.object self) arg
    next.extra.count = h.extra.count + 1 ∧ next.nodes = h.nodes ∧
    next.extra.trace = ⟨id,.object self,[arg],h.extra.count⟩::h.extra.trace :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ComputedAccess
