import Test262LegacyAccessorsCall

/-!
The two constructors accepted by assert.throws have distinct evidence.
A thrown Test262Error requires a lookup of the ordinary constructor on
its prototype. Unsupported calls cannot supply a successful match.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

inductive Raised (h : World) : Bool → Objects.Completion V → Prop where
  | typeError : Raised h false .typeError
  | thrown {id : ObjectId} :
      h.node id = some o → o.prototype = some testPrototype → o.own (key "constructor") = none →
      h.node testPrototype = some p →
      p.own (key "constructor") = some (.data (.object testConstructor) true false true) →
      Raised h true (.throwValue (.object id))

variable {test : Bool} {h : World} {r : Objects.Completion V}

theorem matches_iff : matchesError test h r = true ↔ Raised h test r := by
  constructor
  · intro matched
    cases r with
    | typeError => cases test with
      | true => cases matched
      | false => exact .typeError
    | normal => cases matched
    | throwValue v =>
      cases v with
      | object i =>
        rw [matchesError,Bool.and_eq_true,Bool.and_eq_true] at matched
        obtain ⟨⟨rfl,instanceOK⟩,protoOK⟩ := matched
        cases node : h.node i with
        | none => rw [node] at instanceOK; cases instanceOK
        | some o =>
          rw [node,Option.any] at instanceOK
          obtain ⟨proto,miss⟩ := of_decide_eq_true instanceOK
          cases parent : h.node testPrototype with
          | none => rw [parent] at protoOK; cases protoOK
          | some p =>
            rw [parent,Option.any] at protoOK
            exact .thrown node proto miss parent (of_decide_eq_true protoOK)
      | _ => cases matched
  · intro proof
    cases proof with
    | typeError => rfl
    | thrown node proto miss parent ctor =>
      rw [matchesError,node,parent,Option.any,Option.any]
      rw [decide_eq_true (And.intro proto miss),decide_eq_true ctor]
      rfl

theorem unsupported_error (h : World) (test : Bool) :
    matchesError test h (.throwValue .undef) = false := rfl
end JsProof.Test262.LegacyAccessors
