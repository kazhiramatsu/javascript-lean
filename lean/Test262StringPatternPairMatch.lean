import Test262StringPatternPairInput

/-! Resolve String.prototype.match before evaluating its operand.
The empty immediate invocation allocates a function and then returns
undefined. A later var declaration supplies an undefined binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringPatternPair
open Objects
open Values (Text Datum)
open StringScripts (World)
open StringPattern.Method (matching)
open StringPattern (Selected Fallback uninitialized Uninitialized)

inductive Argument where
  | omitted | primitive (d : Datum) | declared (id : String) | immediate
  deriving Lean.ToExpr

def closure := StringScripts.proto RegExpIterator.functionPrototype

def evaluate (h : World) : Argument → Datum × World
  | .primitive d => (d,h)
  | .immediate => (.undef,(h.allocate closure).2)
  | .declared _ | .omitted => (.undef,h)

inductive Evaluated (h : World) : Argument → Datum → World → Prop where
  | omitted : Evaluated h .omitted .undef h
  | primitive : Evaluated h (.primitive d) d h
  | declared {id : String} : Uninitialized id → Evaluated h (.declared id) .undef h
  | immediate {u : World} : h.node i = none → u.node i = some closure →
      StringScripts.invoke emptyBody u = some (.normal .undef,u) →
      Evaluated h .immediate .undef u

theorem evaluated (h : World) (arg : Argument) :
    Evaluated h arg (evaluate h arg).1 (evaluate h arg).2 := by
  cases arg with
  | omitted => exact .omitted
  | primitive => exact .primitive
  | declared id => exact .declared (uninitialized id)
  | immediate =>
    exact .immediate (h.allocate_fresh closure) (h.node_allocate closure) (empty_body _)

def matched (h : World) (v : Objects.Value) (p : Argument) :
    Option (ObjectId × World) := do
  let (.normal (.object i),u) ← matching.lookup h v | none
  guard (decide (i = matching.owner))
  let (d,b) := evaluate u p
  let (.normal (.object result),t) ← StringPattern.fallback matching b v d | none
  return (result,t)

def Matched (h : World) (v : Objects.Value) (p : Argument) (a : ObjectId) (t : World) :=
  ∃ u d b, Selected matching h v u ∧ Evaluated u p d b ∧
    Fallback matching b v d (.normal (.object a),t)

theorem matched_ok (ok : matched h v p = some (a,t)) : Matched h v p a t := by
  obtain ⟨⟨c,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal x =>
    cases x with
    | object i =>
      obtain ⟨_,id,left⟩ := Assign.bind_some_iff.mp rest
      have eq : i = matching.owner := of_decide_eq_true (GeneratorMeta.guarded id)
      subst i
      obtain ⟨⟨z,b⟩,ran,done⟩ := Assign.bind_some_iff.mp left
      cases z with
      | normal w =>
        cases w <;> cases done
        exact ⟨_,_,_,StringPattern.selected read,evaluated u p,StringPattern.fellBack ran⟩
      | _ => cases done
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.StringPatternPair
