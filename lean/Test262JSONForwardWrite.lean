import Test262JSONWriteHeap
import ObjectArrayWrite

/-! Write operations in forward-modifying callbacks. Pristine
prototypes have no indexed setters. The inherited __proto__ setter
is outside this fragment. Arrays admit ordinary in-range writes and
single-element push. Context objects never escape a callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONForwardWrite
open Objects
open Objects.Assign (bind_some_iff)
open Values (Text)
open GeneratorMeta (V Store ascii)
open ModuleJSON (acceptedGuard)

variable {S : Type}

def read (s : Heap S) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get JSONReviver.noGetters s i k (.object i) s.nodes.length | none
  return v

theorem read_get {s : Heap S} {i k v} (ok : read s i k = some v) :
    Get JSONReviver.noGetters s i k (.object i) s.nodes.length (.normal v,s) := by
  apply get_iff.mpr
  rw [read,Objects.get] at ok
  rw [Objects.get]
  cases step : Objects.search s i k s.nodes.length with
  | none => rw [step] at ok; cases ok
  | some hit =>
    rw [step] at ok
    cases hit with
    | none => cases ok; rfl
    | some found =>
      obtain ⟨owner,desc⟩ := found
      cases desc with
      | data => cases ok; rfl
      | accessor getter => cases getter <;> cases ok <;> rfl

def datum : Option Text → V
  | none => .undef
  | some text => .primitive (.text text)

def Observed (s : Heap S) (ctx : Reviver.Context) :=
  let (id,t) := s.allocate (ctx.image 0)
  s.node id = none ∧
    (∀ j o, s.node j = some o → t.node j = some o) ∧
    ∀ call, Get call t id Reviver.sourceKey (.object id) 2 (.normal (datum ctx.source),t)

theorem observed (s : Heap S) (pristine : s.node 0 = some {}) (ctx : Reviver.Context) :
    Observed s ctx := by
  obtain ⟨fresh,here,prior⟩ := Reviver.fresh_context s 0 ctx
  refine ⟨fresh,prior,?_⟩
  intro call
  apply get_iff.mpr
  rw [Objects.get,Objects.search,here]
  dsimp only
  rw [Reviver.source_slot]
  cases ctx with
  | mk value =>
    cases value with
    | some => rfl
    | none =>
      dsimp only [Option.map_none,Reviver.Context.image,Reviver.fresh]
      dsimp only [Reviver.Context.image,Reviver.fresh] at prior
      rw [Objects.search,prior 0 {} pristine]
      rfl

def store (h : Heap S) (i : ObjectId) (k : Key) (v : V) : Option (Heap S) := do
  let o ← h.node i
  if o.prototype = some 1 then
    let (n,w) ← Arrays.lengthOf o
    let pos ← k.arrayIndex
    guard (pos < n)
    let (true,next) := Arrays.writeElement o n w k v | none
    return h.setNode i next
  else
    guard (o.prototype = some 0 && k != .string (ascii "__proto__"))
    let (.normal true,t) ← Objects.set JSONReviver.noGetters h i k v (.object i) h.nodes.length | none
    return t

theorem ordinary {h : Heap S} {i k v t o} (got : h.node i = some o)
    (proto : o.prototype = some 0) (ok : store h i k v = some t) :
    Set JSONReviver.noGetters h i k v (.object i) h.nodes.length (.normal true,t) := by
  rw [store,got] at ok
  dsimp only [Option.bind_eq_bind,Option.bind] at ok
  rw [proto] at ok
  obtain ⟨_,_,rest⟩ := bind_some_iff.mp ok
  obtain ⟨⟨result,y⟩,done,ok⟩ := bind_some_iff.mp rest
  cases result with
  | normal b =>
    cases b with
    | false => cases ok
    | true => cases ok; exact set_iff.mpr done
  | _ => cases ok

def push (h : Heap S) (i : ObjectId) (v : V) : Option (Heap S) := do
  let o ← h.node i
  guard (o.prototype = some 1 && (o.own (.string (ascii "push"))).isNone)
  let (n,true) ← Arrays.lengthOf o | none
  guard (decide (n < 4096))
  let key := Assign.indexKey n
  guard (decide (key.arrayIndex = some n) && (o.own key).isNone)
  let (true,next) := Arrays.writeElement o n true key v | none
  guard (decide (Arrays.withLength next (n+1) true = next))
  return h.setNode i next

def Pushed (h : Heap S) (i : ObjectId) (v : V) (t : Heap S) :=
  ∃ o n next, h.node i = some o ∧ o.prototype = some 1 ∧
    Arrays.lengthOf o = some (n,true) ∧ n < 4096 ∧
    Arrays.writeElement o n true (Assign.indexKey n) v = (true,next) ∧
    Arrays.lengthOf next = some (n+1,true) ∧ Arrays.withLength next (n+1) true = next ∧
    next.own (Assign.indexKey n) = some (.fresh v) ∧ t = h.setNode i next

theorem pushed {h : Heap S} {i v t} (ok : push h i v = some t) : Pushed h i v t := by
  unfold push at ok
  obtain ⟨o,got,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,brand,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨n,w⟩,len,ok⟩ := bind_some_iff.mp ok
  cases w with
  | false => cases ok
  | true =>
    obtain ⟨_,limit,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,index,ok⟩ := bind_some_iff.mp ok
    let key := Assign.indexKey n
    have slot : key.arrayIndex = some n :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (acceptedGuard index)).1
    have empty : o.own key = none := Option.isNone_iff_eq_none.mp
      (Bool.and_eq_true_iff.mp (acceptedGuard index)).2
    have isArray : o.prototype = some 1 := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (acceptedGuard brand)).1
    cases step : Arrays.writeElement o n true key v with
    | mk okWrite next =>
      rw [step] at ok
      cases okWrite with
      | false => cases ok
      | true =>
        obtain ⟨_,endLength,ok⟩ := bind_some_iff.mp ok
        cases ok
        have size := Arrays.write_length (Arrays.index_ne_length slot) len step
        rw [Arrays.eligible_iff.mpr ⟨n,slot,Nat.le_refl _⟩,slot] at size
        refine ⟨o,n,next,got,isArray,len,of_decide_eq_true (acceptedGuard limit),step,size,
          of_decide_eq_true (acceptedGuard endLength),?_,rfl⟩
        have written := Arrays.write_readback step
        obtain ⟨d,replace,_⟩ := Arrays.write_changed step
        rw [Object.replacement,empty] at replace
        rw [written,Object.replacement,empty]
        cases ext : o.extensible with
        | false => rw [ext] at replace; cases replace
        | true => rfl

end JsProof.Test262.JSONForwardWrite
