import Test262BufferWindowSpecies
import Test262BufferWindowBytes
import Test262BufferBrandRealm

/-!
A single successful slice allocates a fresh block. An exception retains every change made by its hooks and preserves any older destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferWindow
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews
open JsProof.Objects.Buffers.Lock.Window

structure Machine where
  source : Buffer
  state : World
  destination : Option Nat := none

structure Init where
  size : Nat
  cap : Option Nat
  painted : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Init.pattern (i : Init) :=
  if i.painted then BufferCopy.patternAt 0 i.size else []

def begin (i : Init) : Option Machine := do
  guard (i.size ≤ 255)
  let b ← Slots.create false i.size i.cap
  let data ← paint 0 0 i.pattern zeros
  return ⟨⟨b,false⟩,⟨data,[]⟩,none⟩

structure Started (i : Init) (m : Machine) : Prop where
  size : i.size ≤ 255
  shared : Slots.create false i.size i.cap = some m.source.slots
  fresh : m.source.immutable = false ∧ m.state.log = [] ∧ m.destination = none
  filled : paint 0 0 i.pattern zeros = some m.state.data

theorem begin_iff : begin i = some m ↔ Started i m := by
  constructor
  · intro ok
    obtain ⟨_,guarded,ok⟩ := GeneratorMeta.unpack ok
    have size : i.size ≤ 255 := by
      unfold guard at guarded
      split at guarded
      · assumption
      · cases guarded
    obtain ⟨b,made,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨data,stored,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    exact ⟨size,made,⟨rfl,rfl,rfl⟩,stored⟩
  · obtain ⟨⟨b,imm⟩,⟨h,l⟩,d⟩ := m
    rintro ⟨size,made,⟨rfl,rfl,rfl⟩,written⟩
    unfold begin
    simp only [guard,ite_eq_left size]
    apply GeneratorMeta.repack (show some () = some () from rfl)
    apply GeneratorMeta.repack made
    apply GeneratorMeta.repack written
    rfl

theorem Started.stores (ok : Started i m) (le : Bool) : Painted 0 le 0 i.pattern zeros m.state.data :=
  paint_sound ok.filled le

inductive Input where
  | omitted
  | plain (v : Number)
  | hook (changes : List Mark) (value : Number)
  deriving Repr

def Input.run : Input → Hook World
  | .omitted => Window.omitted
  | .plain v => supplied v
  | .hook e v => callback e v

inductive Want where
  | result | detached | range
  deriving Repr

def resume (expect : Want) (m : Machine) : Window.Outcome World → Option Machine
  | (.ok v,b,s) =>
    match expect,m.destination with
    | .result,none =>
      some ⟨b,{s with data := Slice.copy 0 2 v.first v.count s.data},some v.count⟩
    | _,_ => none
  | (.error .detached,b,s) =>
    match expect with
    | .detached => some ⟨b,s,m.destination⟩
    | _ => none
  | (.error .range,b,s) =>
    match expect with
    | .range => some ⟨b,s,m.destination⟩
    | _ => none
  | _ => none

def invoke (m : Machine) (a z : Input) (want : Want) : Option Machine :=
  (slice m.source a.run z.run m.state).bind (resume want m)

structure Invoked (m : Machine) (a z : Input) (want : Want) (next : Machine) : Prop where
  call : ∃ out, Sliced m.source a.run z.run m.state out ∧ resume want m out = some next

theorem invoke_iff : invoke m a z want = some t ↔ Invoked m a z want t := by
  constructor
  · intro ok
    obtain ⟨out,hit,rest⟩ := GeneratorMeta.unpack ok
    exact ⟨out,slice_iff.mp hit,rest⟩
  · rintro ⟨out,sliced,ok⟩
    exact GeneratorMeta.repack (slice_iff.mpr sliced) ok

theorem Invoked.copied (ok : Invoked m a z .result t) :
    ∃ v s, Sliced m.source a.run z.run m.state (.ok v,t.source,s) ∧
      t.destination = some v.count ∧ t.state.log = s.log ∧
      Slice.Copied 0 2 v.first v.count s.data t.state.data ∧
      enter .getter (some (target v)) = .observed true := by
  obtain ⟨⟨r,b,s⟩,sliced,done⟩ := ok.call
  cases r with
  | error e => cases e <;> cases done
  | ok v =>
    cases used : m.destination with
    | some => simp only [resume,used] at done; cases done
    | none =>
      simp only [resume,used] at done
      cases done
      exact ⟨v,s,sliced,rfl,rfl,Slice.copied (by decide) _ _ _,rfl⟩

end JsProof.Test262.BufferWindow
