import Test262IntlBrandAttempt

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBrand
open Objects
open GeneratorMeta (key ascii num flag str V)
open IntrinsicOwn (HasSlot Reads)
open Objects.Iteration

/- Array literal order, GetIterator and IteratorStepValue. All
   observable reads use the state at their point of evaluation. -/
def layout : Indexed.Layout := ⟨0,1⟩
def buffer (vs : List V) := Arrays.build (some 1) vs.length (vs.map some)
def reserve (s : Site) := (ready s).allocate (buffer [])
def first (s : Site) := (reserve s).1
def cells (s : Site) : List V :=
  [.undef,.primitive .null,flag true,str "",.symbol Symbols.firstFree,num 1,
   .object (first s + 1),.object r.holder]
def prefixHeap (s : Site) := (reserve s).2.setNode (first s) (buffer ((cells s).take 6))
def fresh (s : Site) := (prefixHeap s).allocate plain
def upto (s : Site) := (fresh s).2.setNode (first s) (buffer ((cells s).take 7))
def source (s : Site) := (upto s).setNode (first s) (buffer (cells s))
def iterator (s : Site) := (source s).allocate { prototype := some 2 }
def start (s : Site) := Indexed.start (iterator s).2 (first s) .value

structure Installed (s : Site) : Prop where
  newArray : (ready s).node (first s) = none
  nextObject : (fresh s).1 = first s + 1 ∧ (prefixHeap s).node (fresh s).1 = none
  holder : Input.prototype.Readable s (upto s)
  literal : Arrays.literal (some 1) ((cells s).map some) = some (buffer (cells s))
  stored : (source s).node (first s) = some (buffer (cells s)) ∧
    (source s).node (first s + 1) = some plain
  getIterator : ∀ call, Get call (source s) (first s) iteratorKey (.object (first s))
    (source s).nodes.length (.normal (.object 3),source s)
  freshIterator : (source s).node (iterator s).1 = none
  next : ∀ call, Get call (iterator s).2 (iterator s).1 (key "next") (.object (iterator s).1)
    (iterator s).2.nodes.length (.normal (.object 4),(iterator s).2)

def installed (s : Site) : Bool :=
  prototypeRead s (upto s) &&
  decide (Indexed.read (source s) (first s) iteratorKey = some (.object 3)) &&
  decide (Indexed.read (iterator s).2 (iterator s).1 (key "next") = some (.object 4))

theorem setup {s : Site} (ok : installed s = true) : Installed s := by
  rw [installed,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨Heap.allocate_fresh ..,⟨?_,Heap.allocate_fresh ..⟩,readable ok.1.1,rfl,?_,
    Indexed.get_data (of_decide_eq_true ok.1.2),Heap.allocate_fresh ..,
    Indexed.get_data (of_decide_eq_true ok.2)⟩
  · unfold fresh prefixHeap first reserve ready prepare
    split <;> rfl
  · unfold source upto fresh prefixHeap first reserve ready prepare
    split <;> exact ⟨rfl,rfl⟩

def action (s : Site) (slots : Intl.Slots) : ArrayBody.Action Unit := fun self h =>
  if loads s h && !Intl.initialized slots s.owner self then some h else none

def loop (s : Site) (slots : Intl.Slots) :=
  ArrayBody.drain layout (action s slots) (cells s) (start s)

open ArrayBody (Walk active finished)
open Indexed (World Step)

variable {s : Site} {slots : Intl.Slots}

inductive Attempts (s : Site) (slots : Intl.Slots) :
    List V → World Unit → World Unit → Prop where
  | done : Step (Indexed.plain layout) w (j,t) → finished t j → Attempts s slots [] w t
  | next {t : World Unit} : Step (Indexed.plain layout) w (j,t) → active t j x →
      Loaded s t.heap → Intl.Rejects slots s.owner x [] t.heap →
      Attempts s slots xs t z → Attempts s slots (x :: xs) w z

theorem attempts {xs w z} (ok : Walk layout (action s slots) xs w z) :
    Attempts s slots xs w z := by
  induction ok with
  | done step stop => exact .done step stop
  | next step valid called _ ih =>
    rw [action] at called
    split at called
    next read =>
      cases called
      rw [Bool.and_eq_true,Bool.not_eq_true'] at read
      exact .next step valid (loaded read.1) (Intl.reject read.2) ih
    next => cases called

theorem rejects {xs w z} (ok : Attempts s slots xs w z) :
    ∀ x ∈ xs, ∀ (h : Store) (a : List V), Intl.Rejects slots s.owner x a h := by
  induction ok with
  | done => intro _ mem; cases mem
  | next _ _ _ denied _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with eq|rest
    · subst x; exact fun _ _ => Intl.reject (Intl.rejects_iff.mp denied)
    · exact ih x rest

structure Iterated (strict : Bool) (s : Site) (slots : Intl.Slots) (z : World Unit) : Prop where
  setup : Installed s
  binding : IntlGetter.Constant strict {} (key "invalidValues") (.object (first s))
  perStep : ∀ x ∈ cells s, IntlGetter.Constant strict {} (key "invalidValue") x
  walk : Walk layout (action s slots) (cells s) (start s) z
  calls : Attempts s slots (cells s) (start s) z
  exhausted : z.cursor.source = none
  unique : ∀ z', Walk layout (action s slots) (cells s) (start s) z' → z = z'

theorem iterated {z} (strict : Bool) (ready : installed s = true) (ok : loop s slots = some z) :
    Iterated strict s slots z := by
  have walk := ArrayBody.drained ok
  exact ⟨setup ready,IntlGetter.constant ..,fun _ _ => IntlGetter.constant ..,walk,attempts walk,
    walk.exhausted,fun _ other => walk.unique other⟩

end JsProof.Test262.IntlBrand
