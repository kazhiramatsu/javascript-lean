import Test262DateHintMutableLiteral
import ObjectArrayCreate

/-! Missing, literal, one-element array and throwing-object hints.
Neither an array's string coercion nor a poison method is evaluated. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)

inductive Hint where
  | missing
  | atom (x : Datum)
  | wrapped (text : Text)
  | hostile (text : Text)
  deriving Lean.ToExpr

def holder (i : ObjectId) :=
  ({prototype:=some 7} : Object).put (key "toString") (.fresh (.object (i+1)))

def hostile (s : State) (x : Text) :=
  ((s.fresh (holder s.next)).fresh fn).register (s.next+1) (.poison x)

def argument (s : State) : Hint → Option (V × State)
  | .missing => some (.undef,s)
  | .atom x => some (.primitive x,s)
  | .wrapped x => do
    let o ← Arrays.literal (some 8) [some (.primitive (.text x))]
    return (.object s.next,s.fresh o)
  | .hostile x => some (.object s.next,hostile s x)

inductive Argument (s : State) : Hint → V → State → Prop where
  | missing : Argument s .missing .undef s
  | atom : Argument s (.atom x) (.primitive x) s
  | wrapped : Arrays.literal (some 8) [some (.primitive (.text x))] = some o →
      s.heap.node s.next = none → (s.fresh o).heap.node s.next = some o →
      Argument s (.wrapped x) (.object s.next) (s.fresh o)
  | hostileObject : t = hostile s x → s.heap.node s.next = none →
      t.heap.node s.next = some (holder s.next) → t.heap.node (s.next+1) = some fn →
      (functions t).callable t.heap (.object (s.next+1)) = true →
      (functions t).call t.heap (.object (s.next+1)) (.object s.next) [] =
        some (.throwValue (.primitive (.text x)),t.heap) →
      Argument s (.hostile x) (.object s.next) t

theorem evaluated {s x v t} (ok : argument s x = some (v,t)) : Argument s x v t := by
  cases x with
  | missing => cases ok; exact .missing
  | atom => cases ok; exact .atom
  | wrapped x =>
    rw [argument] at ok
    obtain ⟨o,made,r⟩ := Assign.bind_some_iff.mp ok
    cases r
    exact .wrapped made (s.heap.allocate_fresh o) (s.heap.node_allocate o)
  | hostile x =>
    cases ok
    let u := s.fresh (holder s.next)
    have fresh : (hostile s x).heap.node (s.next+1) = some fn := by
      have inc : u.heap.nodes.length = s.next+1 := by
        change (s.heap.nodes ++ [_]).length = _
        rw [List.length_append];rfl
      rw [← inc]
      exact u.heap.node_allocate fn
    have defn : (hostile s x).methods (s.next+1) = some (.poison x) := by
      change (if s.next+1 = s.next+1 then _ else _) = _
      rw [ite_eq_left rfl]
    exact .hostileObject rfl (s.heap.allocate_fresh (holder s.next))
      (Heap.allocate_preserves (s.heap.node_allocate _) fn) fresh
      (registered defn _) (poison defn _ _)

theorem noCoercion (s : State) (receiver hint : ObjectId) :
    ToPrimitive.Steps (functions s) s.heap (.object hint) (.object receiver) (.typeError,s.heap) :=
  .bad rfl

end JsProof.Test262.DateHintMutable
