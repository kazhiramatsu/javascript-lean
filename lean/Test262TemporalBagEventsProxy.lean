import Test262Decimal
import Test262TemporalObservedLog
import Test262TemporalTypesOrder
import Test262TemporalConstruct

/-!
The Temporal helper forwards the Get before wrapping a defined primitive.
The target has no inherited entries for these names. A missing own property
and an own undefined both leave a single event, while the descriptor cases
are distinct in the Proxy invariant check. Slots 4 through 8 are private
to the conversion, as in the invalid-option observer.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBagEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)

abbrev Events := List Text
inductive Scalar where
  | integer (z : Int)
  | tenth (coefficient : Nat) (number : Number)
  | flag (v : Bool)
  | reference (id : ObjectId)
  | text (s : Text)
  | missing
  deriving Repr, Lean.ToExpr

def Scalar.value : Scalar → V
  | .integer z => .primitive (.number (.ofInt z))
  | .tenth _ n => .primitive (.number n)
  | .flag v => .primitive (.flag v)
  | .reference id => .object id
  | .text s => .primitive (.text s)
  | .missing => .undef

def Scalar.safe : Scalar → Bool
  | .integer z => decide (z.natAbs ≤ 2^53)
  | .tenth c n => decide (c < 10^20 ∧ Decimal.ofRatio false c 10 = some n)
  | _ => true

def Scalar.Exact : Scalar → Prop
  | .integer z => (Literal.integer z).Exact
  | .tenth c n => c < 10^20 ∧ Decimal.Rounded false c 10 n
  | _ => True

theorem Scalar.exact_value {x : Scalar} (ok : x.safe = true) : x.Exact := by
  cases x with
  | integer z => exact Literal.exact_value (x := .integer z) ok
  | tenth c n =>
    rw [Scalar.safe,decide_eq_true_eq] at ok
    exact ⟨ok.1,(Decimal.ofRatio_iff ..).mp ok.2⟩
  | _ => trivial

abbrev Entries := List (Text × Scalar)

structure Bag where
  label : Text
  data : Entries
  direct : List Text
  deriving Repr, Lean.ToExpr

def lookup (k : Text) : Entries → Option Scalar
  | [] => none
  | (f,x)::xs => if k = f then some x else lookup k xs

def table : Entries → Object
  | [] => {}
  | (f,x)::xs => (table xs).put (.string f) (.fresh x.value)

theorem own (xs : Entries) (k : Text) :
    (table xs).own (.string k) = (lookup k xs).map (fun v => .fresh v.value) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨f,x⟩ := pair
    rw [lookup,table]
    by_cases same : k = f
    · rw [ite_eq_left same,same,Object.own_put]
      rfl
    · have diff : Key.string k ≠ Key.string f := fun h => same (Key.string.inj h)
      rw [ite_eq_right same,Object.own_put_other _ diff,ih]

theorem leaf (xs : Entries) : (table xs).prototype = none := by
  induction xs with
  | nil => rfl
  | cons pair xs ih => obtain ⟨f,x⟩ := pair; exact ih

def Bag.fetch (b : Bag) (k : Text) := (lookup k b.data).getD .missing
def Bag.path (b : Bag) (k : Text) := b.label ++ [46] ++ k
/-- The pinned propertyBagObserver forwards objects by identity, even
when the key does not occur in its explicit skip list. -/
def Bag.skip (b : Bag) (k : Text) :=
  match b.fetch k with
  | .reference _ => true
  | _ => b.direct.any fun x => decide (x = k)

structure State where
  events : Events
  current : Text
  captured : V

abbrev Store := Heap State

def realm (b : Bag) (s : State) : Store :=
  { nodes := [table b.data,{},{},{},TemporalObserved.wrap,{},{},{},{}], extra := s }

def push (h : Store) (e : Text) : Store :=
  {h with extra := {h.extra with events := h.extra.events ++ [e]}}

def getLabel (p : Text) := ascii "get " ++ p
def callLabel (p : Text) := ascii "call " ++ p

def getter : Calls State := fun id receiver args h =>
  match id,receiver,args with
  | 5,.object 4,[] => (.normal (.object 7),push h (getLabel (h.extra.current ++ ascii ".valueOf")))
  | 6,.object 4,[] => (.normal (.object 8),push h (getLabel (h.extra.current ++ ascii ".toString")))
  | _,_,_ => (.typeError,h)

def result (skip : Bool) : V → V
  | .primitive .undef => .undef
  | x => if skip then x else .object 4

def trap (b : Bag) (h : Store) (key : Key) (receiver : V) : Outcome State V :=
  match key with
  | .symbol _ => (.typeError,h)
  | .string f =>
    let p := b.path f
    let u := push h (getLabel p)
    match Objects.get getter u 0 key receiver u.nodes.length with
    | some (.normal x,s) => (.normal (result (b.skip f) x),{s with extra := ⟨s.extra.events,p,x⟩})
    | _ => (.typeError,u)

def observer (b : Bag) : Proxies.Hooks State :=
  { Proxies.inert with
    link := fun _ i => if i = 1 then .live 0 2 else .ordinary
    lookup := fun h id key =>
      match id,key with
      | 2,.read => (.normal (some 3),h)
      | _,_ => (.typeError,h)
    read := fun h id handler target key receiver =>
      match id,handler,target with
      | 3,2,0 => trap b h key receiver
      | _,_,_ => (.typeError,h) }

def post (b : Bag) (s : State) (k : Text) : State :=
  ⟨s.events ++ [getLabel (b.path k)],b.path k,(b.fetch k).value⟩

theorem forwards (b : Bag) (s : State) (k : Text) (receiver : V) :
    Objects.get getter (realm b s) 0 (.string k) receiver 9 =
      some (.normal (b.fetch k).value,realm b s) := by
  have node : (realm b s).node 0 = some (table b.data) := rfl
  rw [Objects.get,search,node]
  dsimp only
  rw [own]
  unfold Bag.fetch
  cases lookup k b.data with
  | some v => rfl
  | none =>
    dsimp only [Option.map]
    rw [leaf]
    rfl

theorem traps (b : Bag) (s : State) (k : Text) :
    trap b (realm b s) (.string k) (.object 1) =
      (.normal (result (b.skip k) (b.fetch k).value),realm b (post b s k)) := by
  have get := forwards b {s with events := s.events ++ [getLabel (b.path k)]} k (.object 1)
  rw [trap]
  dsimp only
  rw [show Objects.get getter (push (realm b s) (getLabel (b.path k))) 0 (.string k) (.object 1)
      (push (realm b s) (getLabel (b.path k))).nodes.length = _ from get]
  rfl

theorem proxy_get (b : Bag) (s : State) (k : Text) :
    Proxies.get (observer b) getter (realm b s) 1 (.string k) (.object 1) =
      some (.normal (result (b.skip k) (b.fetch k).value),realm b (post b s k)) := by
  have body : (observer b).read (realm b s) 3 2 0 (.string k) (.object 1) =
      (.normal (result (b.skip k) (b.fetch k).value),realm b (post b s k)) := traps b s k
  rw [Proxies.read_normal (f := 3) (handler := 2) (t := 0)
    (o := table b.data) rfl rfl rfl body rfl,own]
  cases lookup k b.data <;> rfl

end JsProof.Test262.TemporalBagEvents
