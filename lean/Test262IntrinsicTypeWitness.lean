import Test262IntrinsicType

/-!
Construct a witness for exactly the ordinary property reads and optional
declaration required by each approved Script. Only the projected slots are
populated. This is not a construction of a complete standard realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicType
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntrinsicOwn (HasSlot slot reads Reads)

def Shape.ref : Shape → V
  | .object | .function _ => .object 3
  | .numeric p => .primitive (.number p.value)
  | .symbol => .symbol 0

def Shape.object3 : Shape → Object
  | .function n => ({} : Object).put (key "length") (.data (num n) false false true)
  | _ => {}

def Shape.callable (s : Shape) (i : ObjectId) : Bool :=
  i == 3 && match s with
    | .function _ => true
    | _ => false

def scope (c : Claim) : Object :=
  match c.alias with
  | some x => ({} : Object).put (key x) (slot .undef)
  | none => {}

def first (s : Shape) : Path → V
  | .global _ => s.ref
  | _ => .object 1

def root (c : Claim) (s : Shape) : Object :=
  (scope c).put (key c.source.root) (.data (first s c.source) true false true)

def node1 (s : Shape) : Path → Object
  | .global _ => {}
  | .field _ x => ({} : Object).put (key x) (.data s.ref true false true)
  | .member _ _ => ({} : Object).put (key "prototype") (.data (.object 2) false false false)

def node2 (s : Shape) : Path → Object
  | .member _ x => ({} : Object).put (key x) (.data s.ref true false true)
  | _ => {}

def exampleHeap (c : Claim) (s : Shape) : Heap Unit :=
  ⟨[root c s,node1 s c.source,node2 s c.source,s.object3],()⟩

theorem example_vars {c : Claim} {s : Shape} (separate : c.separate = true) :
    Declared (exampleHeap c s) 0 c := by
  intro x alias
  refine ⟨root c s,rfl,?_⟩
  rw [Claim.separate,alias] at separate
  have diff : key c.source.root ≠ key x := of_decide_eq_true separate
  rw [root,scope,alias]
  exact (Object.own_put_other _ (Ne.symm diff) _).trans (Object.own_put _ _ _)

theorem example_live (c : Claim) (s : Shape) :
    Live (exampleHeap c s) 0 s.callable s s.ref := by
  cases s with
  | function n =>
    exact .function (by decide) rfl ⟨(Shape.function n).object3,rfl,Object.own_put _ _ _⟩
  | object => exact .object (o := {}) (by decide) rfl rfl
  | symbol => exact .symbol
  | numeric => exact .numeric

theorem example_root (c : Claim) (s : Shape) :
    Reads (exampleHeap c s) 0 (key c.source.root) (first s c.source) :=
  reads (o := root c s) (w := true) (e := false) (c := true) rfl (Object.own_put _ _ _)

theorem example_path (c : Claim) (s : Shape) :
    Resolves (exampleHeap c s) 0 c.source s.ref := by
  have start := example_root c s
  cases path : c.source with
  | global _ => rw [path] at start; exact .global start
  | field name x =>
    rw [path] at start
    refine .field (i := 1) start
      (reads (o := node1 s c.source) (w := true) (e := false) (c := true) rfl ?_)
    rw [path]
    exact Object.own_put _ _ _
  | member name x =>
    rw [path] at start
    refine .member (i := 1) (j := 2) start
      (reads (o := node1 s c.source) (w := false) (e := false) (c := false) rfl ?_)
      (reads (o := node2 s c.source) (w := true) (e := false) (c := true) rfl ?_)
    · rw [path]; exact Object.own_put _ _ _
    · rw [path]; exact Object.own_put _ _ _

theorem Program.Success.realized {p : Program} (ok : p.Success) :
    ∃ s, Approved p s ∧ Ran (exampleHeap p.claim s) 0 s.callable s.ref p := by
  obtain ⟨s,approved,runs⟩ := ok
  exact ⟨s,approved,runs Unit _ 0 s.callable s.ref (example_path p.claim s)
    (example_live p.claim s) (example_vars approved.separate)⟩
end JsProof.Test262.IntrinsicType
