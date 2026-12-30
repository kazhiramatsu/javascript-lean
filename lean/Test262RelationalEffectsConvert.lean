import Test262RelationalEffectsStore

/-!
ECMA-262 2025 §§7.1.1, 20.1.3.7. An inherited valueOf on an ordinary object returns that same object, so the number hint proceeds to its own toString. If both methods are present, any primitive result from valueOf ends conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationalEffects
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken booleanToken numberToken)
open Relational (Op)
open BinaryScript (primitiveLess)

def record (h : Store) (v : Visit) := {h with extra := h.extra ++ [v]}

def mark (h : Store) : Option Store := do
  let (.normal true,next) ← Objects.set deny h 7 (key "accessed") (.primitive (.flag true))
    (.object 7) 1 | none
  pure next

def dispatch (s : Trial) (h : Store) (callee self : V) : Option Returned := do
  match callee,self with
  | .object 4,.object i => pure (.normal self,record h (.inherited i))
  | .object 5,.object 2 =>
    let h ← if s.writes then mark h else some h
    let result := match s with
      | .marked _ _ x _ | .mixed _ x .. => x
    pure (.normal (.primitive result),record h (.own 2 s.a))
  | .object 6,.object i =>
    let (expected,result) := match s with
      | .marked _ _ _ y => (3,y)
      | .mixed _ _ t _ => (2,t)
    guard (i = expected)
    pure (.normal (.primitive result),record h (.own i s.b))
  | _,_ => none

def ops (s : Trial) : Conversion.Operations Journal where
  get h i k := Objects.get deny h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 4 ∨ v = .object 5 ∨ v = .object 6)
  call h method self args := if args = [] then dispatch s h method self else none

def symbol := Symbols.Constant.toPrimitive.id

theorem no_args (ok : (ops s).call h f self args = some result) :
    args = [] ∧ dispatch s h f self = some result := by
  change (if args = [] then dispatch s h f self else none) = _ at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

theorem inherited (s : Trial) (h : Store) (i : ObjectId) :
    (ops s).call h (.object 4) (.object i) [] =
      some (.normal (.object i),record h (.inherited i)) := rfl

theorem inherited_lookup (b x y) :
    let s := Trial.marked .string b x y
    Get deny s.initial 2 Conversion.valueOfKey (.object 2) 2
      (.normal (.object 4),s.initial) ∧
    Get deny s.initial 2 Conversion.toStringKey (.object 2) 1
      (.normal (.object 5),s.initial) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem conversions (s : Trial) :
    Relational.Read (ops s) symbol s.initial s.left (.normal (.primitive s.first),s.between) ∧
    Relational.Read (ops s) symbol s.between s.right (.normal (.primitive s.second),s.final) := by
  constructor <;> apply Conversion.Exotic.run_iff.mp
  all_goals
    cases s with
    | marked a b _ _ => cases a <;> cases b <;> rfl
    | mixed side _ _ _ => cases side <;> rfl

theorem marked_order (a b x y) :
    let s := Trial.marked a b x y
    s.initial.extra = [] ∧ s.between.extra = a.events 2 ∧
    s.final.extra = a.events 2 ++ b.events 3 ∧
    getGlobal s.between "accessed" = some (.normal (.primitive (.flag true)),s.between) ∧
    getGlobal s.final "accessed" = some (.normal (.primitive (.flag true)),s.final) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem prefer_value (side : Bool) (v t x : Datum) :
    let s := Trial.mixed side v t x
    s.final.extra = [.own 2 .value] ∧
    (if side then s.first else s.second) = v := by
  cases side <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.RelationalEffects
