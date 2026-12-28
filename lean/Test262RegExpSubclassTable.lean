import Test262RegExpSubclassSpread
import ObjectArrayIteratorBody

/-! Dense sample tables. In the nested form each row begins with
a separate [pattern, flags] array. In the flat form the flag argument
is supplied at the constructor call. Each row gets a fresh identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass
open Objects
open Objects.Iteration
open StringScripts (World State)
open RegExpTemplate (text)
open Values (Text)

structure Row where
  pattern : Text
  flags : Text
  subject : Text
  replacement : Text
  expected : Text
  deriving Lean.ToExpr

def Row.pair (r : Row) := [text r.pattern,text r.flags]
def Row.tail (r : Row) := [text r.subject,text r.replacement,text r.expected]
def Row.flat (r : Row) := text r.pattern :: r.tail
def Row.cells (r : Row) (h : World) := Objects.Value.object (h.nodes.length + 1) :: r.tail

def entry (nested : Bool) (r : Row) (h : World) : Option (ObjectId × World) := do
  if nested then
    let (i,t) ← rest h (r.cells h)
    let (j,u) ← rest t r.pair
    if j = h.nodes.length + 1 then return (i,u)
    none
  else rest h r.flat

def Entered (nested : Bool) (r : Row) (h : World) (i : ObjectId) (t : World) :=
  if nested then ∃ v, Rest h (r.cells h) i v ∧ Rest v r.pair (h.nodes.length + 1) t
  else Rest h r.flat i t

theorem entered (ok : entry nested r h = some (i,t)) : Entered nested r h i t := by
  unfold entry at ok
  unfold Entered
  split at ok <;> rename_i alt
  · rw [ite_eq_left alt]
    obtain ⟨⟨_,v⟩,first,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨j,u⟩,inner,last⟩ := Assign.bind_some_iff.mp more
    dsimp only at last
    split at last
    next same =>
      subst j
      cases last
      exact ⟨v,packed first,packed inner⟩
    next => cases last
  · exact (ite_eq_right alt).symm ▸ packed ok

def entries (nested : Bool) : List Row → World → Option (List Objects.Value × World)
  | [],h => some ([],h)
  | r :: rs,h => do
    let (i,t) ← entry nested r h
    let (refs,u) ← entries nested rs t
    return (.object i :: refs,u)

inductive Entries (nested : Bool) : List Row → World → List Objects.Value → World → Prop where
  | nil : Entries nested [] h [] h
  | cons : Entered nested r h i u → Entries nested rs u refs t →
      Entries nested (r :: rs) h (.object i :: refs) t

theorem entered_all (ok : entries nested rows h = some (refs,t)) :
    Entries nested rows h refs t := by
  induction rows generalizing h refs with
  | nil => cases ok; exact .nil
  | cons r rs ih =>
    rw [entries] at ok
    obtain ⟨⟨_,_⟩,first,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,tail,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact .cons (entered first) (ih tail)

abbrev Scene := Indexed.World State

def table (nested : Bool) (rows : List Row) (h : World) : Option Scene := do
  let (i,t) ← rest h []
  let (refs,u) ← entries nested rows t
  let a ← Arrays.literal (some 1) (refs.map some)
  start (u.setNode i a) i

def Table (nested : Bool) (rows : List Row) (h : World) (w : Scene) :=
  ∃ i t refs u a, Rest h [] i t ∧ Entries nested rows t refs u ∧
    Arrays.literal (some 1) (refs.map some) = some a ∧ Started (u.setNode i a) i w

theorem prepared (ok : table nested rows h = some w) : Table nested rows h w := by
  unfold table at ok
  obtain ⟨⟨_,_⟩,fresh,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,found,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,built,began⟩ := Assign.bind_some_iff.mp last
  exact ⟨_,_,_,_,_,packed fresh,entered_all found,built,started began⟩

end JsProof.Test262.RegExpSubclass
