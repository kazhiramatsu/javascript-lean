import ObjectIntlLocaleShapesRequests
import ObjectCreate

/-!
The right-hand default expression calls Object.create(null) before
the constructor. The omitted argument instead creates a fresh ordinary
object during option preparation. In either order the complete option
read sequence misses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleShapes
set_option exponentiation.threshold 4096
open Canonical (Tags collectInput)
open Filter (Memory State listAPI)
open OptionBox (Format)
open EmptyOptions (fresh missed)
open Options (keys field)

inductive Shape where
  | standard (arg : Argument)
  | explicit
  deriving Repr, Lean.ToExpr, DecidableEq

def Shape.source : Shape → Argument
  | .standard a => a
  | .explicit => .array false

def Shape.before (s : Shape) :=
  match s with
  | .standard a => a.heap
  | .explicit => Creation.start s.source.heap none

def Shape.options (s : Shape) : Value :=
  match s with
  | .standard _ => .undef
  | .explicit => .object s.source.heap.nodes.length

def Shape.afterInput (s : Shape) := match s with
  | .standard a => a.finish
  | .explicit => s.before

def Shape.target (s : Shape) := s.source.finish.nodes.length
def Shape.ready (s : Shape) := fresh s.source.finish
def Shape.request (s : Shape) := collectInput listAPI s.before s.source.input
def Shape.prepare (s : Shape) :=
  LocaleEntry.prepare listAPI.indexed s.afterInput s.options

def scan (call : Calls State) (h : Memory) (i : ObjectId) : List Key → Option (List Value)
  | [] => some []
  | k::ks => do
    let (.normal v,t) ← get call h i k (.object i) 2 | none
    return v::(← scan call t i ks)

def vacant (ks : List Key) := ks.map fun _ => Value.undef

theorem noneRead (call : Calls State) (h : Memory) (ks : List Key) :
    scan call (fresh h) h.nodes.length ks = some (vacant ks) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [scan,get_iff.mp (missed call h k)]
    simp only [Option.bind_eq_bind,Option.bind_some,ih]
    rfl

structure Prepared (s : Shape) : Prop where
  input : Captured s.source
  literal : s = .explicit → ∀ h, Creation.Creates h s.source.heap none none
    (.normal (.object s.source.heap.nodes.length),s.before)
  locales : s.request = some (.normal s.source.locales,s.afterInput)
  options : s.prepare = some (.normal s.target,s.ready)
  untouched : s.ready.node 0 = some {}
  plain : s.ready.node s.target = some {}
  gets : ∀ call k, Get call s.ready s.target k (.object s.target) 2 (.normal .undef,s.ready)
  values : ∀ call ks, scan call s.ready s.target ks = some (vacant ks)

theorem prepared (s : Shape) : Prepared s := by
  have clean := captured s.source
  refine ⟨clean,?_,?_,?_,Heap.allocate_preserves clean.pristine {},Heap.node_allocate _ _,
    fun call k => missed call _ k,fun call ks => noneRead call _ ks⟩
  · intro eq h
    subst s
    exact .empty
  · cases s with
    | standard a => exact clean.collected
    | explicit => rfl
  · cases s <;> rfl

/-- Host choice is opaque. Within a fixed realm, service, canonical
locale list and all observed option inputs, any stable assignment of
primitive result values (including missing keys) is admitted. -/
abbrev Policy := Format → Tags → List Value → Key → Option Values.Datum

def resultField (policy : Policy) (call : Calls State) (f : Format) (s : Shape) (k : Key) :
    Option (Option Values.Datum) := do
  let (.normal locales,h) ← s.request | none
  let (.normal i,t) ← LocaleEntry.prepare listAPI.indexed h s.options | none
  return policy f locales (← scan call t i (keys f.service)) k

theorem reduced (policy : Policy) (call : Calls State) (f : Format) (s : Shape) (k : Key) :
    resultField policy call f s k =
      some (policy f s.source.locales (vacant (keys f.service)) k) := by
  have ok := prepared s
  have read := ok.options
  unfold Shape.prepare at read
  rw [resultField,ok.locales]
  simp only [Option.bind_eq_bind,Option.bind_some,read,ok.values]
  rfl

structure Observed (policy : Policy) (call : Calls State) (f : Format) (a b : Shape) (k : Key) : Prop where
  first : Prepared a
  second : Prepared b
  agree : ∃ x y, resultField policy call f a k = some x ∧ resultField policy call f b k = some y ∧
    OptionBox.Readback f a.ready k x ∧ OptionBox.Readback f b.ready k y ∧
    Identity.same (OptionBox.answer x) (OptionBox.answer y) = true

theorem comparison {a b : Shape} (tags : a.source.locales = b.source.locales)
    (policy : Policy) (call : Calls State) (f : Format) (k : Key) :
    Observed policy call f a b k := by
  have left := prepared a
  have right := prepared b
  have eq := reduced policy call f a k
  rw [tags] at eq
  exact ⟨left,right,_,_,eq,reduced policy call f b k,
    OptionBox.readback _ _ left.untouched _ _,OptionBox.readback _ _ right.untouched _ _,
    (Identity.same_iff ..).mpr rfl⟩

end JsProof.Objects.Intl.LocaleShapes
