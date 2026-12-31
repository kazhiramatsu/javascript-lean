import ObjectRegExpLegacySnapshot
import Test262RegExpContext

/-! The one regular expression is compiled from the literal before
the snapshot. The initial exec must succeed. Once it has returned, the
remaining checks will quantify over all possible legacy field strings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceStatics
open Objects
open Values (Text Number)
open Strings (allowed allowed_iff)
open RegExpLegacySnapshot (saved Preserved preserved)
open RegExpLegacyAccess (Convert World)

abbrev View := RegExpLegacySnapshot.Result

structure Seed where
  pattern : String
  subject : Text
  deriving Repr, Lean.ToExpr

def allocate (p : RegExpContext.Literal) :=
  StringFlags.create ⟨RegExpContext.initial,{}⟩ p.flags

def entered (x : Seed) (p : RegExpContext.Literal) :=
  RegExpContext.invoke p.rule (allocate p).1 .exec (.text x.subject) (allocate p).2.heap

def fired (x : Seed) : Bool :=
  match (RegExpContext.literal x.pattern).bind (entered x) with
  | some (.normal (some _),_) => true
  | _ => false

def Fired (x : Seed) : Prop :=
  ∃ p, RegExpContext.literal x.pattern = some p ∧
    p.rule.body.upper ≤ p.rule.count ∧ p.rule.count = p.rule.body.slots.length ∧
    RegExpContext.initial.node (allocate p).1 = none ∧
    (allocate p).2.heap.node (allocate p).1 = some StringFlags.literal ∧
    StringFlags.original (allocate p).2.scope (allocate p).1 = some p.flags ∧
    ∃ id finalHeap, RegExpContext.Invoked p.rule (allocate p).1 .exec (.text x.subject)
      (allocate p).2.heap (.normal (some id),finalHeap)

theorem executed {x : Seed} (ok : fired x = true) : Fired x := by
  unfold fired at ok
  cases decoded : RegExpContext.literal x.pattern with
  | none => rw [decoded] at ok; cases ok
  | some p =>
    rw [decoded,Option.bind_some] at ok
    have init := StringFlags.fresh ⟨RegExpContext.initial,{}⟩ p.flags
    have groups := RegExpContext.bounded decoded
    refine ⟨p,decoded,groups.1,groups.2,init.1,init.2.1,init.2.2.1,?_⟩
    cases hit : entered x p with
    | none => rw [hit] at ok; cases ok
    | some output =>
      obtain ⟨result,t⟩ := output
      cases result with
      | typeError | throwValue => rw [hit] at ok; cases ok
      | normal id =>
        cases id with
        | none => rw [hit] at ok; cases ok
        | some i => exact ⟨i,t,RegExpContext.invoked hit⟩

end JsProof.Test262.StringReplaceStatics
