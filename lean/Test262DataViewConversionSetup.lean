import Test262ByteConversions
import Test262DataViewBytes

/-! Allocate a fresh ArrayBuffer and a DataView over the whole block.
An optional Uint8Array alias is validated against that same block by
the existing indexed access evaluator. Only the forEach callback may
write, and every admitted store starts at offset zero. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConversion
open Objects DataViews
open ByteConversions (Field)
open DataViewBytes (World Event)

inductive Mode where
  | numeric (field : Field)
  | big (undefinedTypeError fractionRangeError : Bool)
  deriving Repr, Lean.ToExpr

def Mode.format : Mode → Format
  | .numeric f => f.format
  | .big .. => .bigInt64

def Mode.allowed : Mode → Bool
  | .numeric f => decide (f ≠ .clamped)
  | .big typeError rangeError => typeError && rangeError

structure Program where
  buffer : String
  view : String
  size : Nat
  alias : Option String
  mode : Mode
  returnedUndefined : Bool
  deriving Repr, Lean.ToExpr

def setup (p : Program) : DataViewBytes.Program :=
  .bind p.buffer (.buffer p.size) true ::
  .bind p.view (.view (.named p.buffer) 0 none) true ::
  match p.alias with
  | none => []
  | some name => [.bind name (.bytes (.named p.buffer) 0 none) true]

structure Site where
  world : World
  buffer : ObjectId
  view : ObjectId
  slot : Slot

def start (p : Program) : Option Site := do
  let ([],w) ← DataViewBytes.run {} (setup p) | none
  let id ← w.scope.target p.buffer
  let v ← w.scope.target p.view
  let slot ← DataViewTable.slots w.scope.heap v
  return ⟨w,id,v,slot⟩

structure Started (p : Program) (s : Site) : Prop where
  allocated : DataViewBytes.Runs {} (setup p) [] s.world
  buffer : s.world.scope.target p.buffer = some s.buffer
  view : s.world.scope.target p.view = some s.view
  slot : DataViewTable.slots s.world.scope.heap s.view = some s.slot

theorem start_iff : start p = some s ↔ Started p s := by
  constructor
  · intro ok
    obtain ⟨⟨events,w⟩,setupDone,rest⟩ := Assign.bind_some_iff.mp ok
    cases events with
    | cons => cases rest
    | nil =>
      obtain ⟨_,bh,more⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,vh,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨_,slot,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact ⟨DataViewBytes.run_iff.mp setupDone,bh,vh,slot⟩
  · intro ok
    rw [start,DataViewBytes.run_iff.mpr ok.allocated]
    dsimp only [Bind.bind,Option.bind]
    rw [ok.buffer]
    dsimp only
    rw [ok.view]
    dsimp only
    rw [ok.slot];rfl

def Site.access (s : Site) (p : Program) (value : Option Objects.Value) : Access :=
  ⟨⟨value.isSome,p.mode.format⟩,s.buffer,0,false,value⟩

def aliasCheck (s : Site) (p : Program) : Bool :=
  match p.alias with
  | none => true
  | some name => decide (p.mode.format = .uint8 ∧ s.world.scope.byte name 0 = some (s.access p none))

def shape (s : Site) (p : Program) : Bool :=
  p.returnedUndefined && (p.mode.allowed && (aliasCheck s p &&
    decide (s.slot.buffer = s.buffer ∧ s.slot.offset = 0 ∧
      s.slot.size s.view (s.world.scope.observe s.buffer) = some p.size ∧
      p.mode.format.width ≤ p.size)))

def check (p : Program) :=
  match start p with
  | none => false
  | some s => shape s p

structure Ready (p : Program) (s : Site) : Prop extends Started p s where
  result : p.returnedUndefined = true
  admitted : p.mode.allowed = true
  identity : s.slot.buffer = s.buffer
  origin : s.slot.offset = 0
  capacity : s.slot.size s.view (s.world.scope.observe s.buffer) = some p.size
  sized : p.mode.format.width ≤ p.size
  shared : ∀ name, p.alias = some name →
    p.mode.format = .uint8 ∧ s.world.scope.byte name 0 = some (s.access p none)

theorem alias_iff : aliasCheck s p = true ↔
    ∀ name, p.alias = some name →
      p.mode.format = .uint8 ∧ s.world.scope.byte name 0 = some (s.access p none) := by
  unfold aliasCheck
  cases p.alias with
  | none => exact ⟨(fun _ _ no => by cases no),fun _ => rfl⟩
  | some name =>
    constructor
    · rintro yes _ eq
      cases eq
      exact of_decide_eq_true yes
    · intro ok;exact decide_eq_true (ok name rfl)

theorem check_iff : check p = true ↔ ∃ s, Ready p s := by
  unfold check
  cases found : start p with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨s,valid⟩
      rw [start_iff.mpr valid.toStarted] at found
      cases found
  | some s =>
    simp only [shape,Bool.and_eq_true,alias_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨r,ok,alias,ident,off,size,fits⟩
      exact ⟨s,start_iff.mp found,r,ok,ident,off,size,fits,alias⟩
    · rintro ⟨s',valid⟩
      cases Option.some.inj (found.symm.trans (start_iff.mpr valid.toStarted))
      exact ⟨valid.result,valid.admitted,valid.shared,valid.identity,valid.origin,
        valid.capacity,valid.sized⟩

theorem Ready.located (ok : Ready p s) (write : Bool) :
    locate s.slot s.view (s.world.scope.observe s.slot.buffer) ⟨write,p.mode.format⟩ 0 =
      .ok 0 := by
  rw [locate,ok.identity,ok.capacity]
  dsimp only
  rw [Nat.zero_add,ite_eq_left ok.sized,ok.origin]

theorem Ready.initial (ok : Ready p s) : s.world.writes = [] :=
  ok.allocated.effects.final

def actions (value : Objects.Value) : Conversions DataViewRange.State :=
  {index := fun t => (.ok 0,t)
   value := fun _ t => (.ok value,t)
   little := false
   observe := DataViewRange.State.observe}

theorem Ready.prepares (ok : Ready p s) (v : Option Objects.Value) :
    Prepares (DataViewTable.slots s.world.scope.heap) (.object s.view)
      ⟨v.isSome,p.mode.format⟩ (actions (v.getD .undef)) s.world.scope
      (.ok (s.access p v),s.world.scope) := by
  have found : DataViews.read (DataViewTable.slots s.world.scope.heap) (.object s.view) =
      some (s.view,s.slot) := by rw [DataViews.read,ok.slot];rfl
  apply prepares_iff.mp
  rw [prepare,found]
  cases v with
  | none =>
    change DataViews.finish ⟨false,p.mode.format⟩ (actions .undef)
      s.view s.slot 0 none s.world.scope = _
    rw [DataViews.finish]
    dsimp only [actions]
    rw [ok.located false,ok.identity];rfl
  | some value =>
    change DataViews.finish ⟨true,p.mode.format⟩ (actions value)
      s.view s.slot 0 (some value) s.world.scope = _
    rw [DataViews.finish]
    dsimp only [actions]
    rw [ok.located true,ok.identity];rfl

end JsProof.Test262.DataViewConversion
