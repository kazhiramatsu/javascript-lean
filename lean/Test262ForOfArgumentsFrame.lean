import Test262ForOfRead
import ObjectArgumentsMap
import ObjectArraySearchWindow
import NumberPrecision

/-!
Arguments objects retain ordinary writable length and data properties.
The formal parameter map is materialized on every assignment. All three
indices remain valid for the whole aliasing fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Arguments
open Objects.Assign (indexKey lengthKey)
abbrev Atom := Objects.Value
abbrev Binding := Objects.Arguments.Binding

def num (i : Nat) : Atom := .primitive (.number (.ofNat i))

def lookup (o : Objects.Object) (i : Nat) : Option Atom :=
  match o.own (indexKey i) with
  | some (.data v true true true) => some v
  | _ => none

def write (o : Objects.Object) (i : Nat) (x : Atom) : Objects.Object :=
  o.put (indexKey i) (.fresh x)

theorem write_length {i} (small : i < Objects.Arrays.maxLength) (o x) :
    (write o i x).own lengthKey = o.own lengthKey :=
  Objects.Arguments.index_frame _ _ _ small

theorem read_write (o i x) : lookup (write o i x) i = some x := by
  rw [lookup,write,Objects.Object.own_put]
  rfl

theorem read_actual (xs : List Atom) (i : Nat)
    (small : xs.length ≤ Objects.Arrays.maxLength) (idx : i < Objects.Arrays.maxLength) :
    lookup (Objects.Arguments.visible 0 xs) i = Objects.Arguments.atIndex xs i := by
  rw [lookup,Objects.Arguments.initial_index _ _ _ small idx]
  cases Objects.Arguments.atIndex xs i <;> rfl

/-- The only formal parameter lists are () and (a,b,c). The latter
is called with exactly three values. No parameter can be deleted. -/
structure Triple where
  a : Binding
  b : Binding
  c : Binding

def triple (strict : Bool) (a b c : Atom) : Triple :=
  ⟨⟨a,!strict⟩,⟨b,!strict⟩,⟨c,!strict⟩⟩

structure Frame where
  args : Objects.Object
  params : Option Triple

def initial (xs : List Atom) (p : Option Triple) : Frame :=
  ⟨Objects.Arguments.visible 0 xs,p⟩

def Frame.Length (f : Frame) (n : Nat) : Prop :=
  f.args.own lengthKey = some (Objects.Arguments.size n)

theorem initial_length (xs p) : (initial xs p).Length xs.length :=
  Objects.Arguments.initial_length 0 xs

/-- Assignment to a named parameter materializes an updated descriptor
precisely when its own index is linked to that binding. -/
def putLinked (o : Objects.Object) (i : Nat) (b : Binding) :=
  if b.linked then write o i b.value else o

theorem linked_effect (o i b) :
    lookup (putLinked o i b) i = (if b.linked then some b.value else lookup o i) := by
  rw [putLinked]
  split
  · exact read_write ..
  · rfl

theorem linked_length {i} (small : i < Objects.Arrays.maxLength) (o b) :
    (putLinked o i b).own lengthKey = o.own lengthKey := by
  rw [putLinked]
  split
  · exact write_length small _ _
  · rfl

def rotate (o : Objects.Object) (p : Triple) (i : Nat) : Frame :=
  let a := { p.a with value := p.b.value }
  let b := { p.b with value := p.c.value }
  let c := { p.c with value := num i }
  let first := putLinked o 0 a
  let second := putLinked first 1 b
  ⟨putLinked second 2 c,some ⟨a,b,c⟩⟩

theorem rotate_length (o p i) :
    (rotate o p i).args.own lengthKey = o.own lengthKey := by
  dsimp only [rotate]
  rw [linked_length (by decide),linked_length (by decide),linked_length (by decide)]

theorem unmapped (o a b c i) : (rotate o (triple true a b c) i).args = o := rfl

theorem mapped (o a b c i) : (rotate o (triple false a b c) i).args =
    write (write (write o 0 b) 1 c) 2 (num i) := rfl

end JsProof.Test262.ForOf.Arguments
