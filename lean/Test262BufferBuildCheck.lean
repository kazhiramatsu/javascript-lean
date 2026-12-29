import ObjectBufferBuild
import Test262BufferSlotsDecode

/-!
Check the exact same error class, ordinary property query, Web-visible callback log
or sequence of DataView reads on the actual byte count. Byte indices cannot wrap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBuild
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


def readByte (b : Fresh) (i : Nat) : Option Objects.Value :=
  let op := DataViews.Operation.mk false .uint8
  let v := DataViews.Slot.mk b.id 0 (some b.slots.size)
  match DataViews.locate v (b.id + 1) (.live b.slots.size) op i with
  | .error _ => none
  | .ok position => DataViews.readZero DataViews.zeros ⟨op,b.id,position,false,none⟩

theorem read_iff (b : Fresh) (i : Nat) :
    readByte b i = some (.primitive (.number .posZero)) ↔ i < b.slots.size := by
  let v := DataViews.Slot.mk b.id 0 (some b.slots.size)
  let op := DataViews.Operation.mk false .uint8
  have size : v.size (b.id+1) (.live b.slots.size) = some b.slots.size := by
    exact DataViews.fixed_size rfl (Nat.le_of_eq (Nat.zero_add _))
  constructor
  · intro ok
    unfold readByte at ok
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i hit
      obtain ⟨n,cap,bound,_⟩ := DataViews.located_iff.mp hit
      have eq := Option.some.inj (cap.symm.trans size)
      subst n
      exact bound
  · intro good
    have access : DataViews.locate v (b.id+1) (.live b.slots.size) op i = .ok (v.offset + i) :=
      DataViews.located_iff.mpr ⟨_,size,good,rfl⟩
    unfold readByte
    dsimp only
    rw [access]
    exact DataViews.fresh_read (a := ⟨op,b.id,v.offset+i,false,none⟩) (fun _ => rfl) rfl

inductive Test where
  | error (kind : Build.Error)
  | field (k : Accessor) (expected : Datum)
  | log (length : Nat) (first second : Text)
  | bytes (reads : List (Nat × Nat))
  deriving Repr, DecidableEq, Lean.ToExpr

def Test.count : Test → Nat
  | .log .. => 4
  | .bytes reads => reads.length
  | _ => 1

def pushed : Event → List Text
  | .valueOf => [BufferSlots.Read.ascii "valueOf"]
  | .toString => [BufferSlots.Read.ascii "toString"]
  | _ => []

def answer (q : Nat × Nat) (b : Fresh) :=
  decide (readByte b q.1 = some (.primitive (.number (.ofNat q.2))))

def verifies (test : Test) (result : Step Fresh) : Bool :=
  match test,result with
  | .error e,(.error actual,_) => decide (actual = e)
  | .field k wanted,(.ok block,_) => BufferSlots.query k block.slots (some wanted)
  | .bytes reads,(.ok block,_) => reads.all fun r => answer r block
  | .log len first second,(.error .type,t) =>
    let xs := t.extra.flatMap pushed
    decide (xs.length = len ∧ xs = [first,second])
  | _,_ => false

theorem field_checked {k expected block h}
    (ok : verifies (.field k expected) (.ok block,h) = true) :
    BufferSlots.Observes k block.slots (some expected) := BufferSlots.query_iff.mp ok

theorem order_checked {len a b t}
    (ok : verifies (.log len a b) (.error .type,t) = true) :
    (t.extra.flatMap pushed).length = len ∧ t.extra.flatMap pushed = [a,b] :=
  of_decide_eq_true ok

theorem each_byte {reads block h}
    (ok : verifies (.bytes reads) (.ok block,h) = true) :
    ∀ q ∈ reads, readByte block q.1 = some (.primitive (.number (.ofNat q.2))) := by
  intro q member
  exact of_decide_eq_true ((checked_all _ _).mp ok q member)

structure Case where
  request : Request
  test : Test
  deriving Repr, DecidableEq, Lean.ToExpr

def execute (host : Host) (c : Case) : Option (Step Fresh) :=
  match create host c.request with
  | some t => if verifies c.test t then some t else none
  | none => none

def Executed (host : Host) (c : Case) (out : Step Fresh) :=
  Created host c.request out ∧ verifies c.test out = true

theorem execute_iff : execute host c = some out ↔ Executed host c out := by
  constructor
  · intro ok
    unfold execute at ok
    split at ok
    · rename_i done
      split at ok
      · rename_i yes
        cases ok; exact ⟨create_iff.mp done,yes⟩
      · cases ok
    · cases ok
  · rintro ⟨yes,ok⟩
    rw [execute,create_iff.mpr yes]
    exact ite_eq_left ok

end JsProof.Test262.BufferBuild
