import Test262TemporalIncrementSpread

/-!
A new ordinary target for every options argument, including spreads. Complete each pre-existing field before evaluating the roundingIncrement expression and defining its own data property.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrement
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t : World S}
  {i j d : ObjectId} {p : Program} {l : Layout} {f : Options.Field} {o : Object}
  {v : Objects.Value} {x : Number} {s : Text}

def base (r : Realm) (d : ObjectId) : Layout → Object
  | .direct => plain r
  | .smallest u => small r u
  | .spread u _ => shared r u d

def bag (r : Realm) (l : Layout) (d : ObjectId) (x : Number) : Object :=
  put (base r d l) .roundingIncrement (.primitive (.number x))

def Fill (l : Layout) (w : World S) (i j d : ObjectId) (t : World S) : Prop :=
  match l with
  | .direct => t = w
  | .smallest u => Defines w j .smallestUnit (.primitive (.text u)) t
  | .spread u _ => Spread w i j u d t

theorem fill (pre : Table r w l i d) :
    let j := w.heap.nodes.length
    ∃ t, Fill l (w.push (plain r) none) i j d t ∧
      t.heap.node j = some (base r d l) ∧ w.extendsHeap t := by
  let j := w.heap.nodes.length
  let u := w.push (plain r) none
  obtain ⟨fresh,node,_,wu⟩ := World.push_state w (plain r) none
  cases l with
  | direct => exact ⟨u,rfl,node,wu⟩
  | smallest s =>
    exact ⟨replace u j (small r s),define node rfl rfl _,define_at node _,frame fresh wu _⟩
  | spread s _ =>
    have src : w.heap.node i = some (shared r s d) := pre.2.1
    have ne : i ≠ j := Nat.ne_of_lt (Heap.node_lt src)
    obtain ⟨done,hit⟩ := spread (w := u) (wu.2 _ _ src).1 node ne
    exact ⟨copied r u j s d,done,hit,frame fresh (frame fresh wu (small r s)) _⟩

structure Literal (r : Realm) (l : Layout) (i d : ObjectId) (e : Expr) (x : Number)
    (w t : World S) : Prop where
  fresh : w.heap.node w.heap.nodes.length = none
  evaluated : ∃ u, Fill l (w.push (plain r) none) i w.heap.nodes.length d u ∧
    ValueOf e x ∧ Defines u w.heap.nodes.length .roundingIncrement (.primitive (.number x)) t
  result : t.heap.node w.heap.nodes.length = some (bag r l d x)

theorem literal {e} (pre : Table r w l i d) (value : ValueOf e x) :
    ∃ t, Literal r l i d e x w t ∧ w.extendsHeap t := by
  obtain ⟨u,assembled,node,wu⟩ := fill pre
  have ext : (base r d l).extensible = true := by cases l <;> rfl
  have missing : (base r d l).own (fieldKey .roundingIncrement) = none := by cases l <;> rfl
  have fresh := (World.push_state w (plain r) none).1
  exact ⟨replace u w.heap.nodes.length (bag r l d x),
    ⟨fresh,⟨u,assembled,value,define node ext missing _⟩,define_at node _⟩,frame fresh wu _⟩

def relative (l : Layout) (d : ObjectId) : Objects.Value :=
  match l with
  | .spread _ _ => .object d
  | _ => .undef

theorem lookup (clean : Clean r w) (node : w.heap.node j = some (bag r l d x)) :
    Fetch w j .largestUnit .undef ∧
    Fetch w j .relativeTo (relative l d) ∧
    Fetch w j .roundingIncrement (.primitive (.number x)) := by
  have proto : (bag r l d x).prototype = some r.objectProto := by cases l <;> rfl
  refine ⟨absent clean node proto (by cases l <;> rfl),?_,fetch node (Object.own_put ..)⟩
  cases l with
  | direct | smallest => exact absent clean node proto rfl
  | spread => exact fetch node rfl

end JsProof.Test262.TemporalIncrement
