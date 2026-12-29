import Test262IteratorProxyFieldCalls

/-! for-of captures next on the helper once and requests another value
only after reading the preceding value. The loop body is empty. The
mapper and counter return normal results on this accepted path. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyField
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Cell Memory data nextFn dispatch Dispatched)
open IteratorTrap (Graph)
open IteratorPlan (staticRead static_get)
open IteratorResult (doneKey valueKey)

structure Program where
  initial : Nat
  limit : Nat
  separator : Text
  goal : Text
  deriving Repr, Lean.ToExpr

abbrev Point := Bool × Memory

def tick (g : Graph) (n id : Nat) : Point → Option Point
  | (true,h) => some (true,h)
  | (false,h) => do
    let (.normal (.object j),t) ← dispatch (hooks g n) h id .next | none
    guard (!(data t).invalid)
    let .primitive (.flag done) ← staticRead t j doneKey | none
    if done then return (true,t)
    let _ ← staticRead t j valueKey
    return (false,t)

def drain (g : Graph) (n id : Nat) : Nat → Point → Option Memory
  | 0,(ended,h) => if ended then some h else none
  | fuel+1,x => (tick g n id x).bind (drain g n id fuel)

def Read (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  ∀ op : Calls Cell, Get op h i k (.object i) h.nodes.length (.normal v,h)

inductive Drained (g : Graph) (n id : Nat) : Memory → Memory → Prop where
  | stop : Dispatched (hooks g n) h id .next (.normal (.object j),t) →
      (data t).invalid = false → Read t j doneKey (.primitive (.flag true)) →
      Drained g n id h t
  | more : Dispatched (hooks g n) h id .next (.normal (.object j),t) →
      (data t).invalid = false → Read t j doneKey (.primitive (.flag false)) →
      Read t j valueKey v → Drained g n id t u → Drained g n id h u

def Reaches (g : Graph) (n id : Nat) (x : Point) (z : Memory) :=
  if x.1 then x.2 = z else Drained g n id x.2 z

theorem previous {g n id x y u} (ok : tick g n id x = some y) (tail : Reaches g n id y u) :
    Reaches g n id x u := by
  obtain ⟨ended,h⟩ := x
  cases ended with
  | true => cases ok; exact tail
  | false =>
    change Drained g n id h u
    rw [tick] at ok
    obtain ⟨_,step,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next eq =>
      cases eq
      obtain ⟨_,clean,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨tag,done,rest⟩ := Assign.bind_some_iff.mp rest
      have called := IteratorTrace.dispatch_iff.mp step
      have valid := IteratorTrace.false_of_guard clean
      cases tag with
      | primitive d =>
        cases d with
        | flag finished =>
          cases finished with
          | true =>
            cases rest
            dsimp [Reaches] at tail
            subst u
            exact .stop called valid (static_get done)
          | false =>
            obtain ⟨_,value,ran⟩ := Assign.bind_some_iff.mp rest
            cases ran
            exact .more called valid (static_get done) (static_get value) tail
        | _ => cases rest
      | _ => cases rest
    · cases rest

theorem drained {g n id fuel x u} (ok : drain g n id fuel x = some u) :
    Reaches g n id x u := by
  induction fuel generalizing x with
  | zero =>
    obtain ⟨ended,h⟩ := x
    cases ended with
    | false => cases ok
    | true => cases ok; exact (rfl : u = u)
  | succ m ih =>
    rw [drain] at ok
    obtain ⟨y,step,rest⟩ := Assign.bind_some_iff.mp ok
    exact previous step (ih rest)

-- No call to the mapper or source next is permitted during creation.
def unstarted : IteratorProxyMap.Body := ⟨0,none,none,[]⟩

def readLog (h : Memory) (log : ObjectId) : Option (List V) := do
  let o ← h.node log
  guard (decide (o.prototype = some IteratorTrace.arrayProto))
  let .primitive (.number size) ← staticRead h log Assign.lengthKey | none
  let .natural n := ArraySearch.truncate size | none
  guard (decide (n ≤ 63) && size.strictEqual (.ofNat n))
  IteratorStream.readItems h log 0 n

-- Keep all separators while avoiding repeated reduction of the accumulated prefix.
def renderLog (sep : Text) (i : Nat) : List Text → Text
  | [] => []
  | word :: words => if i = 0 then word ++ renderLog sep (i+1) words
    else sep ++ (word ++ renderLog sep (i+1) words)

private theorem regroup (a b c : Text) : (a ++ b) ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem renderLog_eq (sep : Text) (i : Nat) (a : Text) (words : List Text) :
    ArrayJoin.render sep i a words = a ++ renderLog sep i words := by
  induction words generalizing i a with
  | nil =>
    change a = a ++ []
    induction a with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  | cons word words ih =>
    rw [ArrayJoin.render,ih,renderLog]
    split
    · exact regroup _ _ _
    · rw [regroup,regroup]

def joined (h : Memory) (log : ObjectId) (sep : Text) : Option Text := do
  let xs ← readLog h log
  let words ← xs.mapM IteratorEager.toText
  let text := renderLog sep 0 words
  guard (decide (text.length ≤ 9007199254740991))
  return text

def Joined (h : Memory) (log : ObjectId) (sep goal : Text) :=
  ∃ xs words, readLog h log = some xs ∧
    xs.mapM IteratorEager.toText = some words ∧ ArrayJoin.render sep 0 [] words = goal ∧
    goal.length ≤ 9007199254740991

theorem joined_ok {h log sep goal} (ok : joined h log sep = some goal) : Joined h log sep goal := by
  obtain ⟨xs,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨words,cast,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,length,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨xs,words,read,cast,renderLog_eq sep 0 [] words,of_decide_eq_true (guarded length)⟩

def begin (p : Program) : Option (Graph × Nat × Point) := do
  let (g,h) ← setup p.initial
  let (q,id,t) ← IteratorProxyMap.prepare g unstarted h
  guard (decide (staticRead t id IteratorStream.iteratorKey =
    some (.object IteratorStream.identityFn)))
  guard (decide (staticRead t id Keyed.Constructor.nextKey = some (.object nextFn)))
  guard (decide (g.relay.log = q.relay.log))
  return (q,id,false,t)

def execute (p : Program) : Option Text := do
  let (q,id,x) ← begin p
  let z ← drain q p.limit id 5 x
  joined z q.relay.log p.separator

def check (p : Program) := decide (execute p = some p.goal)

def Verified (p : Program) := ∃ g h q id t z,
  setup p.initial = some (g,h) ∧ IteratorProxyMap.Prepared g unstarted h q id t ∧
  Read t id IteratorStream.iteratorKey (.object IteratorStream.identityFn) ∧
  Read t id Keyed.Constructor.nextKey (.object nextFn) ∧
  Drained q p.limit id t z ∧ Joined z g.relay.log p.separator p.goal

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  have pass : execute p = some p.goal := of_decide_eq_true ok
  unfold execute at pass
  obtain ⟨⟨q,id,x⟩,setupDone,rest⟩ := Assign.bind_some_iff.mp pass
  obtain ⟨z,ran,log⟩ := Assign.bind_some_iff.mp rest
  unfold begin at setupDone
  obtain ⟨⟨g,h⟩,first,rest⟩ := Assign.bind_some_iff.mp setupDone
  obtain ⟨⟨q',id',t⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,iterator,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,next,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  rw [← of_decide_eq_true (guarded same)] at log
  exact ⟨g,h,q,id,t,z,first,IteratorProxyMap.prepared made,
    static_get (of_decide_eq_true (guarded iterator)),static_get (of_decide_eq_true (guarded next)),
    drained ran,joined_ok log⟩

end JsProof.Test262.IteratorProxyField
