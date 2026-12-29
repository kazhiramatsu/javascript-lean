import Test262AsyncAtomicNotifyWait

/-!
Result allocation projects the capability into a distinct native promise shell and a fresh ordinary object. The shell's internal promise state lives in the ledger. Constructor and prototype identities are fixed by the embedding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicNotify
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open Objects (Heap Object ObjectId Calls get)
open AtomicImmediate (asyncKey valueKey)

structure Prototypes where
  promise : ObjectId
  ordinary : ObjectId

structure Exposed where
  capability : Nat
  promise : ObjectId
  result : ObjectId

def shell (p : Prototypes) : Object := {prototype := some p.promise}

def filled (p : Prototypes) (promise : ObjectId) :=
  let first := (AtomicImmediate.empty p.ordinary).put asyncKey (.fresh (.primitive (.flag true)))
  first.put valueKey (.fresh (.object promise))

theorem descriptors (p : Prototypes) (k : ObjectId) :
    (filled p k).prototype = some p.ordinary ∧
    (filled p k).creationOrder = [asyncKey,valueKey] ∧
    (filled p k).own asyncKey = some (.data (.primitive (.flag true)) true true true) ∧
    (filled p k).own valueKey = some (.data (.object k) true true true) :=
  ⟨rfl,rfl,rfl,rfl⟩

def allocate (p : Prototypes) (id : Nat) (h : Heap S) : Exposed × Heap S :=
  let (promise,h) := h.allocate (shell p)
  let (result,h) := h.allocate (filled p promise)
  (⟨id,promise,result⟩,h)

structure Present (p : Prototypes) (h : Heap S) (value : Exposed) : Prop where
  promise : h.node value.promise = some (shell p)
  result : h.node value.result = some (filled p value.promise)
  distinct : value.promise ≠ value.result

theorem allocated (p : Prototypes) (id : Nat) (h : Heap S) :
    let (x,t) := allocate p id h
    Present p t x ∧ x.capability = id ∧ h.node x.promise = none ∧
      (h.allocate (shell p)).2.node x.result = none ∧ t.extra = h.extra ∧
      ∀ i o, h.node i = some o → t.node i = some o := by
  let u := (h.allocate (shell p)).2
  let result := filled p h.nodes.length
  have hit : u.node h.nodes.length = some (shell p) := h.node_allocate _
  have free : u.node u.nodes.length = none := u.allocate_fresh result
  have ne : h.nodes.length ≠ u.nodes.length := by
    intro bad
    rw [bad,free] at hit
    cases hit
  exact ⟨⟨Heap.allocate_preserves hit result,u.node_allocate result,ne⟩,rfl,
    h.allocate_fresh (shell p),free,rfl,
    fun _ _ old => Heap.allocate_preserves (Heap.allocate_preserves old (shell p)) result⟩

theorem Present.reads {p : Prototypes} {h : Heap S} {x : Exposed}
    (ok : Present p h x) (call : Calls S) :
    get call h x.result asyncKey (.object x.result) 1 =
      some (.normal (.primitive (.flag true)),h) ∧
    get call h x.result valueKey (.object x.result) 1 =
      some (.normal (.object x.promise),h) := by
  constructor
  · rw [Objects.get,Objects.search,ok.result]
    rfl
  · rw [Objects.get,Objects.search,ok.result]
    rfl

def issue (p : Prototypes) (j : Nat) (h : Heap S) : Nat → List Exposed × Heap S
  | 0 => ([],h)
  | n+1 =>
    let (x,u) := allocate p j h
    let (xs,v) := issue p (j+2) u n
    (x::xs,v)

def Exposed.waiter (caller : Nat) (x : Exposed) := sleeper caller x.capability

structure Issued (p : Prototypes) (j n : Nat) (h : Heap S) (xs : List Exposed) (t : Heap S) : Prop where
  count : xs.length = n
  state : t.extra = h.extra
  retain : ∀ i o, h.node i = some o → t.node i = some o
  present : ∀ x ∈ xs, Present p t x
  waiters : ∀ caller, xs.map (Exposed.waiter caller) = requests caller j n

theorem issued (p : Prototypes) (j n : Nat) (h : Heap S) :
    Issued p j n h (issue p j h n).1 (issue p j h n).2 := by
  induction n generalizing j h with
  | zero => exact ⟨rfl,rfl,fun _ _ r => r,fun _ bad => (by cases bad),fun _ => rfl⟩
  | succ n ih =>
    let x := (allocate p j h).1
    let u := (allocate p j h).2
    have later := ih (j+2) u
    have now : Present p u x := (allocated p j h).1
    refine ⟨congrArg Nat.succ later.count,later.state,?_,?_,?_⟩
    · exact fun i o old => later.retain i o ((allocated p j h).2.2.2.2.2 i o old)
    · intro v mem
      cases mem with
      | head => exact ⟨later.retain _ _ now.promise,later.retain _ _ now.result,now.distinct⟩
      | tail _ rest => exact later.present _ rest
    · intro caller
      change sleeper caller j :: ((issue p (j+2) u n).1.map (Exposed.waiter caller)) = _
      rw [later.waiters]
      rfl

end JsProof.Test262.AsyncAtomicNotify
