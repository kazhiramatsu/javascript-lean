import Test262JSONStringRealm
import ObjectArrayCreate

/-! Left-to-right evaluation of a closed expression fragment.
Slots distinguish elisions from present undefined. Literal properties
are data definitions, without inherited setter calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringValue
open Objects
open Values (Datum Text)
open GeneratorMeta (V ascii)
open JSONStringRealm (State localValue)
open JSONDirect (Literal)
open Objects.Assign (bind_some_iff)

inductive Tag where
  | object | string | number | boolean
  deriving Repr, Lean.ToExpr

inductive Term where
  | literal (lit : Literal)
  | symbol
  | variableRef (name : String)
  | emptyFunction
  | boxed (tag : Tag) (lit : Literal)
  | sparse (length : Nat)
  | array (slots : List (Option Term))
  | record (properties : List (Text × Term))
  deriving Repr, Lean.ToExpr

def undef : Term := .literal (.plain .undef)

def valid : Tag → Datum → Bool
  | .string,.text _ | .number,.number _ | .boolean,.flag _ => true
  | .object,.text _ | .object,.number _ | .object,.flag _ | .object,.big _ => true
  | _,_ => false

def allocate (s : State) (o : Object) : V × State :=
  let (i,t) := s.allocate o
  (.object i,t)

def addBox (s : State) (datum : Datum) : V × State :=
  let (i,t) := s.allocate (Reviver.fresh 0)
  (.object i,{t with extra := {t.extra with wrappers := (i,datum)::t.extra.wrappers}})

def addFunction (s : State) : V × State :=
  let (i,t) := s.allocate (Reviver.fresh 0)
  (.object i,{t with extra := {t.extra with functions := i::t.extra.functions}})

theorem boxed {s d i t} (ok : addBox s d = (.object i,t)) : JSONStringRealm.wrapped t i = some d := by
  unfold addBox at ok
  dsimp only at ok
  cases ok
  change JSONStringRealm.lookupBox s.nodes.length ((s.nodes.length,d)::s.extra.wrappers) = _
  rw [JSONStringRealm.lookupBox,ite_eq_left rfl]

theorem function {s i t} (ok : addFunction s = (.object i,t)) :
    JSONStringRealm.callable t i = true := by
  unfold addFunction at ok
  dsimp only at ok
  cases ok
  change (decide (s.nodes.length = s.nodes.length) || _) = true
  rw [decide_eq_true rfl]
  rfl

abbrev Eval := State → Term → Option (V × State)

def slots (evaluate : Eval) (s : State) :
    List (Option Term) → Option (Arrays.Slots × State)
  | [] => some ([],s)
  | none::tail => do
    let (values,t) ← slots evaluate s tail
    return (none::values,t)
  | some x::tail => do
    let (v,t) ← evaluate s x
    let (values,u) ← slots evaluate t tail
    return (some v::values,u)

def assign (evaluate : Eval) (s : State) (o : Object) :
    List (Text × Term) → Option (Object × State)
  | [] => some (o,s)
  | (key,x)::tail => do
    guard (key != ascii "__proto__")
    let (v,t) ← evaluate s x
    assign evaluate t (o.put (.string key) (.fresh v)) tail

def eval : Nat → Eval
  | 0,_,_ => none
  | _+1,s,.literal lit => do return (.primitive (← lit.eval),s)
  | _+1,s,.symbol => some (.symbol s.extra.symbols,
      {s with extra := { s.extra with symbols := s.extra.symbols+1 }})
  | _+1,s,.variableRef name => do return (← localValue s name,s)
  | _+1,s,.emptyFunction => some (addFunction s)
  | _+1,s,.boxed tag lit => do
    let datum ← lit.eval
    guard (valid tag datum)
    return addBox s datum
  | _+1,s,.sparse n => do
    guard (n ≤ 4096)
    return allocate s (Arrays.build (some 1) n [])
  | n+1,s,.array terms => do
    let (xs,t) ← slots (eval n) s terms
    return allocate t (← Arrays.literal (some 1) xs)
  | n+1,s,.record terms => do
    let (o,t) ← assign (eval n) s (Reviver.fresh 0) terms
    return allocate t o

def evaluate := eval 64

theorem array {s terms result} (ok : evaluate s (.array terms) = some result) :
    ∃ xs t array, slots (eval 63) s terms = some (xs,t) ∧
      Arrays.literal (some 1) xs = some array ∧ result = allocate t array := by
  unfold evaluate at ok
  rw [eval] at ok
  obtain ⟨⟨xs,t⟩,items,ok⟩ := bind_some_iff.mp ok
  obtain ⟨o,fresh,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨xs,t,o,items,fresh,rfl⟩

theorem property {evaluate s o name term tail result}
    (ok : assign evaluate s o ((name,term)::tail) = some result) :
    ∃ v t, evaluate s term = some (v,t) ∧
      (o.put (.string name) (.fresh v)).own (.string name) = some (.fresh v) ∧
      assign evaluate t (o.put (.string name) (.fresh v)) tail = some result := by
  rw [assign] at ok
  obtain ⟨_,_,more⟩ := bind_some_iff.mp ok
  obtain ⟨⟨v,t⟩,read,rest⟩ := bind_some_iff.mp more
  exact ⟨_,_,read,Object.own_put _ _ _,rest⟩

end JsProof.Test262.JSONStringValue
