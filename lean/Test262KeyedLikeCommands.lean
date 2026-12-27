import Test262KeyedLikeIterator

/-!
Run ordinary commands through the native projection. A set-like call
also verifies the identity of the right operand and extracts its actual
record before entering the common transition system.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Binding)
open KeyedCombine (Call)

structure State where
  data : KeyedTable.State := KeyedCombine.start
  arg : Option Instance := none

def create (s : State) (b : Binding) (x : String) (shape : Shape) : Option State := do
  guard s.arg.isNone
  guard (KeyedCombine.writable s.data b x)
  let (arg,t) ← build s.data shape
  return ⟨KeyedTable.assign t b x (.object arg.self),some arg⟩

def Created (s : State) (b : Binding) (x : String) (shape : Shape) (z : State) :=
  s.arg = none ∧ KeyedCombine.writable s.data b x = true ∧
    ∃ arg t, Built s.data shape arg t ∧
      z = ⟨KeyedTable.assign t b x (.object arg.self),some arg⟩

def combine (s : State) (c : Call) : Option (V × KeyedTable.State) := do
  let arg ← s.arg
  let (i,j) ← KeyedCombine.resolve s.data c
  guard (decide (j = arg.self))
  let (xs,r,h) ← lookup arg s.data i
  let (answer,_) ← Keyed.Combine.run (hooks h arg xs) c.op 132 .fresh (.start r.size)
  return KeyedCombine.make {s.data with heap := h} answer

def Combined (s : State) (c : Call) (v : V) (t : KeyedTable.State) :=
  ∃ arg i xs r h answer last, s.arg = some arg ∧ KeyedCombine.Resolved s.data c i arg.self ∧
    Captured arg s.data i xs r h ∧
    Keyed.Combine.Runs (hooks h arg xs) c.op .fresh (.start r.size) answer last ∧
    KeyedCombine.make {s.data with heap := h} answer = (v,t)

def run (s : State) : Cmd → Option State
  | .shape b x shape => create s b x shape
  | .assign b x c => do
    guard (KeyedCombine.writable s.data b x)
    let (v,t) ← combine s c
    return {s with data := KeyedTable.assign t b x v}
  | .check c yes => do
    let (v,t) ← combine s c
    guard (decide (v = flag yes))
    return {s with data := t}
  | .ordinary cmd => do
    return {s with data := ← KeyedCombine.run s.data cmd}

def Step (s z : State) : Cmd → Prop
  | .shape b x shape => Created s b x shape z
  | .assign b x c => KeyedCombine.writable s.data b x = true ∧
      ∃ v t, Combined s c v t ∧ z = {s with data := KeyedTable.assign t b x v}
  | .check c yes => ∃ t, Combined s c (flag yes) t ∧ z = {s with data := t}
  | .ordinary cmd => ∃ t, KeyedCombine.Step s.data t cmd ∧ z = {s with data := t}

variable {s z : State} {x : String} {v : V} {c : Call} {t : KeyedTable.State}
  {b : Binding} {shape : Shape} {cmd : Cmd}

theorem create_iff : create s b x shape = some z ↔ Created s b x shape z := by
  constructor
  · intro ok
    obtain ⟨_,empty,ok⟩ := unpack ok
    obtain ⟨_,free,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack ok
    cases done
    exact ⟨Option.isNone_iff_eq_none.mp (guarded empty),guarded free,_,_,build_iff.mp made,rfl⟩
  · rintro ⟨empty,free,_,_,made,rfl⟩
    exact repack (x := ()) (by rw [empty];rfl)
      (repack (x := ()) (by rw [free];rfl) (repack (build_iff.mpr made) rfl))

theorem combine_sound (ok : combine s c = some (v,t)) : Combined s c v t := by
  obtain ⟨_,arg,ok⟩ := unpack ok
  obtain ⟨⟨_,j⟩,found,ok⟩ := unpack ok
  obtain ⟨_,id,ok⟩ := unpack ok
  have eq := of_decide_eq_true (guarded id)
  rw [eq] at found
  obtain ⟨⟨_,_,_⟩,acquired,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
  exact ⟨_,_,_,_,_,_,_,arg,KeyedCombine.resolve_iff.mp found,lookup_iff.mp acquired,
    Keyed.Combine.run_sound ran,Option.some.inj done⟩

theorem step_sound (ok : run s cmd = some z) : Step s z cmd := by
  cases cmd with
  | shape => exact create_iff.mp ok
  | assign =>
    obtain ⟨_,free,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
    cases done;exact ⟨guarded free,_,_,combine_sound ran,rfl⟩
  | check =>
    obtain ⟨⟨_,_⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,eq,done⟩ := unpack ok
    cases of_decide_eq_true (guarded eq)
    cases done;exact ⟨_,combine_sound ran,rfl⟩
  | ordinary =>
    obtain ⟨_,ran,done⟩ := unpack ok
    cases done;exact ⟨_,KeyedCombine.step_sound ran,rfl⟩
end JsProof.Test262.KeyedLike
