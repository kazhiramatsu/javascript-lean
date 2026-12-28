import Test262RegExpSplitHooks

/-! An ordinary object declaration allocates the receiver before its
function-valued constructor. The frame keeps a named splitter's
identity and code together. Its mutable state stays in the heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Objects
open Values (Datum)
open RegExpClosures (write localVar read_back)
open StringScripts (World proto)
open RegExpSplitRealm (holder)

inductive Initializer where
  | value (d : Datum)
  | record (fields : Fields)
  | receiver
  | machine (b : Machine)
  deriving Lean.ToExpr

abbrev Decl := String × Initializer

structure Frame where
  heap : World
  saved : Option (String × ObjectId × Machine) := none

def initial : Frame := ⟨RegExpSplitRealm.initial,none⟩

def receiver (h : World) :=
  let (i,t) := h.allocate (proto 0)
  let (fn,u) := holder t
  let o := proto 0 [(SpeciesConstructor.ctorKey,.fresh (.object fn))]
  (i,u.setNode i o)

def initValue (x : Frame) (name : String) : Initializer → Option (Objects.Value × Frame)
  | .value d => some (.primitive d,x)
  | .receiver =>
    let (i,t) := receiver x.heap
    some (.object i,{x with heap := t})
  | .record fields => do
    let (i,y) ← RegExpResult.literal field (RegExpResult.start x.heap) fields
    return (.object i,{x with heap := y.heap})
  | .machine b => do
    let (i,t) ← make b x.heap
    return (.object i,⟨t,some (name,i,b)⟩)

inductive Initialized (x : Frame) (name : String) : Initializer → Objects.Value → Frame → Prop where
  | value : Initialized x name (.value d) (.primitive d) x
  | receiver : receiver x.heap = (i,t) → Initialized x name .receiver (.object i) {x with heap := t}
  | record : RegExpResult.Literal field (RegExpResult.start x.heap) fs i y →
      Initialized x name (.record fs) (.object i) {x with heap := y.heap}
  | machine : Made b x.heap i t →
      Initialized x name (.machine b) (.object i) ⟨t,some (name,i,b)⟩

theorem initialized (ok : initValue x name e = some (v,y)) : Initialized x name e v y := by
  cases e with
  | value => cases ok;exact .value
  | receiver => cases ok;exact .receiver rfl
  | record =>
    rw [initValue] at ok
    obtain ⟨⟨i,z⟩,built,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .record (RegExpResult.built built)
  | machine =>
    rw [initValue] at ok
    obtain ⟨⟨i,t⟩,built,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .machine (made built)

def Frame.bind (x : Frame) (name : String) (v : Objects.Value) :=
  {x with heap := write x.heap name v}

def load : Frame → List Decl → Option Frame
  | x,[] => some x
  | x,(name,e) :: xs => do
    let (v,y) ← initValue x name e
    load (y.bind name v) xs

inductive Loaded : Frame → List Decl → Frame → Prop where
  | nil : Loaded x [] x
  | cons : Initialized x name e v y → localVar (y.bind name v).heap name = some v →
      Loaded (y.bind name v) xs z → Loaded x ((name,e) :: xs) z

theorem loaded (hit : load x xs = some y) : Loaded x xs y := by
  induction xs generalizing x with
  | nil => cases hit;exact .nil
  | cons d xs ih =>
    obtain ⟨name,e⟩ := d
    rw [load] at hit
    obtain ⟨⟨v,z⟩,start,rest⟩ := Assign.bind_some_iff.mp hit
    exact .cons (initialized start) (read_back _ _ _) (ih rest)

end JsProof.Test262.RegExpSplitDynamic
