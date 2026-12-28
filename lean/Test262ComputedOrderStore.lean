import Test262ComputedOrderSyntax

/-!
Script evaluation installs each descriptor into the same ordinary object heap. A generator method is allocated with its two resumable segments and is never entered by successful observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedOrder
open Values (Text Datum Number)
open Objects
open Classes.WithComputed (Prim constantBody putMethod keyOf applyAccess)

open Classes (Store)

structure Frame where
  site : Site
  ctor : ObjectId
  proto : ObjectId
  deriving Repr

def Frame.target (f : Frame) := if f.site = .instance then f.proto else f.ctor

/-- A named base class with its default constructor has arity zero. The
    length/name pair is created before the non-configurable prototype. -/
def begin : Site → Option (Frame × Store)
  | .literal =>
    let (o,h) := Classes.empty.allocate {}
    some (⟨.literal,o,o⟩,h)
  | s => do
    let (c,h) := Classes.empty.allocate {}
    let (p,h) := h.allocate {}
    let h ← Classes.define h c "length" (.data (.primitive (.number (.ofNat 0))) false false true)
    let h ← Classes.define h c "name" (.data (.primitive (.text [67])) false false true)
    let h ← Classes.define h c "prototype" (.data (.object p) false false false)
    let h ← Classes.define h p "constructor" (.data (.object c) true false true)
    pure (⟨s,c,p⟩,h)

def store (h : Store) (target : ObjectId) (key : Key) (d : Descriptor) : Option Store := do
  let o ← h.node target
  pure (h.setNode target (o.put key d))

def Frame.install (f : Frame) (h : Store) (key : Key) : ValueDef → Option Store
  | .data s => do
    guard (f.site = .literal)
    store h f.target key (.fresh (.primitive (.text s)))
  | .method s =>
    putMethod h f.ctor f.target key .ordinary (constantBody (.text s)) (decide (f.site = .literal))
  | .generator a b => do
    let body : Classes.GeneratorBody :=
      ⟨[constantBody (.natural a),constantBody (.natural b)],{}⟩
    let (id,h) := Classes.allocateGenerator f.ctor body h
    store h f.target key (.data (.object id) true (decide (f.site = .literal)) true)

def build (env : Env) (f : Frame) (h : Store) : List Item → Option Store
  | [] => some h
  | i::tail => do
    let k ← i.name.evaluate env
    let h ← f.install h k i.value
    build env f h tail

inductive Installed (env : Env) (f : Frame) :
    Store → List Item → List Key → Store → Prop
  | done : Installed env f h [] [] h
  | step {i : Item} : i.name.evaluate env = some k →
      f.install h k i.value = some next → Installed env f next tail ks final →
      Installed env f h (i::tail) (k::ks) final

theorem Installed.length {env f h xs keys last} (run : Installed env f h xs keys last) :
    xs.length = keys.length := by
  induction run with
  | done => rfl
  | step _ _ _ ih => exact congrArg Nat.succ ih

theorem Installed.replay {env f h xs keys last} (run : Installed env f h xs keys last) :
    build env f h xs = some last := by
  induction run with
  | done => rfl
  | step name install _ ih => rw [build,name]; simp only [Option.bind_eq_bind,Option.bind_some,install,ih]

theorem build_order {env f h xs last} (ok : build env f h xs = some last) :
    ∃ keys, Installed env f h xs keys last := by
  induction xs generalizing h with
  | nil => cases ok; exact ⟨[],.done⟩
  | cons i tail ih =>
    cases key : i.name.evaluate env with
    | none => rw [build,key] at ok; cases ok
    | some k =>
      simp only [build,key,Option.bind_eq_bind,Option.bind_some] at ok
      cases next : f.install h k i.value with
      | none => rw [next] at ok; cases ok
      | some h' =>
        rw [next] at ok
        obtain ⟨ks,rest⟩ := ih ok
        exact ⟨k::ks,.step key next rest⟩

end JsProof.Test262.ComputedOrder
