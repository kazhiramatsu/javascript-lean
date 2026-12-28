import Test262WeakLifeExpression

/-!
Each public statement produces exactly one observation frame.
Assignment requires a statically known normal result and an existing
binding for an update. The expected operand of sameValue is evaluated
from the post-expression public state. The comparison can only accept a
normal completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (State Leaf value bound verifyRead)
open Weak (Method Frame Action Reply)

def normal : Reply → Bool
  | .normal _ => true
  | _ => false

def raises : Reply → Bool
  | .typeError => true
  | _ => false

def same (eq : Bool) (expected : V) : Reply → Bool
  | .normal actual => decide (decide (actual = expected) = eq)
  | _ => false

def writable (s : State) (x : String) (update : Bool) :=
  decide ((ObjectBox.lookup s.heap x).isSome = update)

def write (s : State) (x : String) (v : V) : State :=
  {s with heap := ObjectBox.put s.heap x v}

def plan (s : State) : Command → Option (Frame × State)
  | .assign update x e => do
    guard (writable s x update)
    let (a,t) ← expression s e
    let v ← output a
    return (⟨a,same true v⟩,write t x v)
  | .raises e => do
    let (a,t) ← expression s e
    return (⟨a,raises⟩,t)
  | .normal e => do
    let (a,t) ← expression s e
    return (⟨a,normal⟩,t)
  | .same truth e right => do
    let (a,t) ← expression s e
    let (v,z) ← eval t right
    return (⟨a,same truth v⟩,z)

def Planned (s : State) (f : Frame) (z : State) : Command → Prop
  | .assign update x e =>
    (ObjectBox.lookup s.heap x).isSome = update ∧
    ∃ a t v, Expression s a t e ∧ (∀ σ, (Weak.run σ a).1 = .normal v) ∧
      f = ⟨a,same true v⟩ ∧ z = write t x v
  | .raises e => ∃ a, Expression s a z e ∧ f = ⟨a,raises⟩
  | .normal e => ∃ a, Expression s a z e ∧ f = ⟨a,normal⟩
  | .same truth e right =>
    ∃ a t v, Expression s a t e ∧ Evaluated t v z right ∧ f = ⟨a,same truth v⟩

def frames (s : State) : List Command → Option (List Frame × State)
  | [] => some ([],s)
  | c::cs => do
    let (f,t) ← plan s c
    let (fs,z) ← frames t cs
    return (f::fs,z)

inductive Plans : State → List Command → List Frame → State → Prop
  | done : Plans s [] [] s
  | more : Planned s f t c → Plans t cs fs z → Plans s (c::cs) (f::fs) z

variable {s z : State} {c : Command} {cs : List Command} {f : Frame} {fs : List Frame}

theorem same_true {x y} : same true x (.normal y) = true ↔ y = x := by
  rw [same,decide_eq_true_eq,decide_eq_true_eq]

theorem same_false {x y} : same false x (.normal y) = true ↔ y ≠ x := by
  rw [same,decide_eq_true_eq,decide_eq_false_iff_not]

theorem planned (ok : plan s c = some (f,z)) : Planned s f z c := by
  cases c with
  | assign =>
    obtain ⟨_,check,more⟩ := unpack ok
    obtain ⟨⟨_,_⟩,ran,more⟩ := unpack more
    obtain ⟨_,known,done⟩ := unpack more
    cases done
    exact ⟨of_decide_eq_true (guarded check),_,_,_,interpreted ran,known_output known,rfl,rfl⟩
  | normal | raises =>
    obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
    cases done
    exact ⟨_,interpreted ran,rfl⟩
  | same =>
    obtain ⟨⟨_,_⟩,ran,more⟩ := unpack ok
    obtain ⟨⟨_,_⟩,right,done⟩ := unpack more
    cases done
    exact ⟨_,_,_,interpreted ran,evaluated right,rfl⟩

theorem compiled (ok : frames s cs = some (fs,z)) : Plans s cs fs z := by
  induction cs generalizing s fs with
  | nil => cases ok;exact .done
  | cons _ _ ih =>
    obtain ⟨⟨_,_⟩,one,more⟩ := unpack ok
    obtain ⟨⟨_,_⟩,tail,done⟩ := unpack more
    cases done
    exact .more (planned one) (ih tail)
end JsProof.Test262.WeakLife
