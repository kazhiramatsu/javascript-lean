import Test262HTMLDDANullishOps
import NumberOrder

/-! A fresh ordinary object or dense array is observed within one
comparison. Only the selected primitive result escapes. The repeated
function therefore has no persistent writes between iterations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HTMLDDANullish
open Objects
open GeneratorMeta (V key num flag str)
open HTMLDDAGetMethod (slot root tag initial getter hostId World Trace)
open Values (Number)

def functionProto : ObjectId := 3
def builtin : ObjectId := 4
def objectCtor : ObjectId := 5
def arrayCtor : ObjectId := 6
def arrayProto : ObjectId := 7
def instanceKey := Key.symbol Symbols.Constant.hasInstance.id
def ctor (p : ObjectId) : Object := {prototype := some functionProto,properties := [(key "prototype",.data (.object p) false false false)]}
def home : World := {initial with nodes := initial.nodes ++ [
  {prototype := some root,properties := [(instanceKey,.data (.object builtin) false false false)]},
  {prototype := some functionProto},ctor root,ctor arrayProto,{prototype := some root}]}

def newId := home.nodes.length

def plain (x : Option V) : Object := {prototype := some root,properties :=
  match x with
  | none => []
  | some v => [(key "x",.fresh v)]}

def fetch (h : World) (i : ObjectId) (k : Key) :=
  Objects.get getter h i k (.object i) h.nodes.length

def load (h : World) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← fetch h i k | none
  return v

def protoOps : HasInstance.Ops Trace := {
  callable := fun _ i => i == arrayCtor || i == objectCtor
  target := fun _ _ => none
  delegate := fun _ _ _ => none
  prototype := fun h i => fetch h i (key "prototype")
  walk := HasInstance.ordinaryWalk}

def member (h : World) (i : ObjectId) (v : V) : Option V := do
  let .object fn ← load h i instanceKey | none
  guard (fn = builtin)
  let (.normal b,_) ← HasInstance.run protoOps h (.object i) v | none
  return flag b

theorem literal_membership (o : Object) (i p : ObjectId)
    (pair : (i = objectCtor ∧ p = root) ∨ (i = arrayCtor ∧ p = arrayProto))
    (parent : o.prototype = some p) :
    Reach (home.allocate o).2 newId p ∧
    member (home.allocate o).2 i (.object newId) = some (flag true) := by
  refine ⟨.edge (home.node_allocate o) parent,?_⟩
  cases o
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases parent <;> rfl

inductive Basis where
  | scalar (v : V)
  | field (v : V)
  | indexed (v : V)
  | object | array | host
  deriving Repr, Lean.ToExpr

structure Basic where
  left : Basis
  right : V
  expected : V
  deriving Repr, Lean.ToExpr

def literalValue (o : Object) (rhs : V) (last : World → ObjectId → Option V) : Option V := do
  let (id,h) := home.allocate o
  let .object selected := fallback (.object id) rhs | none
  last h selected

def basicValue (rhs : V) : Basis → Option V
  | .scalar v => some (fallback v rhs)
  | .host => do
    let v ← load home hostId (key "IsHTMLDDA")
    return str (HTMLDDA.typeName slot (fallback v rhs) "function")
  | .field v => literalValue (plain (some v)) rhs fun h i => load h i (key "x")
  | .indexed v => do
    let o ← Arrays.literal (some arrayProto) [some v]
    literalValue o rhs fun h i => load h i (Assign.indexKey 0)
  | .object => literalValue (plain none) rhs fun h i => member h objectCtor (.object i)
  | .array => do
    let o ← Arrays.literal (some arrayProto) []
    literalValue o rhs fun h i => member h arrayCtor (.object i)

def passes (b : Basic) :=
  (basicValue b.right b.left).any (fun actual => HTMLDDA.strict actual b.expected)

def Holds (b : Basic) :=
  ∃ actual, basicValue b.right b.left = some actual ∧ HTMLDDA.strict actual b.expected = true

theorem holds {b} (ok : passes b = true) : Holds b := by
  unfold passes at ok
  cases hit : basicValue b.right b.left with
  | none => rw [hit] at ok; cases ok
  | some value => rw [hit] at ok; exact ⟨value,hit,ok⟩

theorem host_result (rhs : V) :
    Get getter home hostId (key "IsHTMLDDA") (.object hostId) home.nodes.length (.normal tag,home) ∧
    basicValue rhs .host = some (str "undefined") := ⟨get_iff.mpr rfl,rfl⟩

def Increment (i : Nat) :=
  (Number.ofNat i).finiteUnits = some (false,i * 2^1074) ∧
  (Number.ofNat (i+1)).finiteUnits = some (false,i * 2^1074 + 2^1074)

inductive Repeated (body : List Basic) (limit : Nat) : Nat → Prop where
  | done : (Number.ofNat limit).lt (.ofNat limit) = false → Repeated body limit limit
  | next : (Number.ofNat i).lt (.ofNat limit) = true →
      (∀ b ∈ body, Holds b) → Increment i → Repeated body limit (i+1) → Repeated body limit i

theorem repeated {body limit} (bound : limit ≤ 2^53) (ok : ∀ b ∈ body, Holds b)
    {i n} (remaining : i+n = limit) : Repeated body limit i := by
  induction n generalizing i with
  | zero =>
    change i = limit at remaining
    subst i
    exact .done (by rw [Number.natural_lt bound bound,decide_eq_false (Nat.lt_irrefl _)])
  | succ n ih =>
    have less : i < limit := by
      rw [← remaining]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have small : i+1 ≤ 2^53 := Nat.le_trans less bound
    have pre := Nat.le_trans (Nat.le_succ i) small
    refine .next ?_ ok ⟨Number.natural_exact pre,?_⟩ (ih ?_)
    · rw [Number.natural_lt pre bound,decide_eq_true less]
    · rw [Number.natural_exact small,Nat.succ_mul]
    · rw [Nat.succ_add]; exact remaining

end JsProof.Test262.HTMLDDANullish
