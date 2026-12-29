import Test262HTMLDDANullishBasic

/-! A getter performs an ordinary read and a value-only write with
the original receiver. A coalescing expression evaluates its left
side once, threading the heap even when no right side is needed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HTMLDDANullish
open Objects
open GeneratorMeta (V num key)
open HTMLDDAGetMethod (slot Trace World getter logEvent)

def objId := newId + 1
def objValue : V := .object objId

def counters : World :=
  let (_,h) := home.allocate {prototype := some functionProto}
  (h.allocate {prototype := some HTMLDDAGetMethod.root,properties := [
    (key "count",.fresh (num 0)),(key "x",.accessor (some newId) none true true)]}).2

def increment (h : World) : Option World := do
  let old ← load h objId (key "count")
  let (.ok v,_) ← BinaryScript.applyValues (.numeric .add) old (num 1) BinaryScript.initial | none
  let (.normal true,t) ← Objects.set getter h objId (key "count") v objValue h.nodes.length | none
  return t

def hook (result : Values.Text) : Calls Trace := fun fn self args h =>
  if fn = newId ∧ self = objValue ∧ args = [] then
    match increment h with
    | some t => (.normal (.primitive (.text result)),logEvent t (.getter self))
    | none => (.typeError,h)
  else (.typeError,h)

theorem getter_updates {result h fn self args v t}
    (hit : hook result fn self args h = (.normal v,t)) :
    fn = newId ∧ self = objValue ∧ args = [] ∧ v = .primitive (.text result) ∧
    ∃ h', increment h = some h' ∧ t = logEvent h' (.getter self) := by
  unfold hook at hit
  split at hit
  next yes =>
    split at hit
    next h' changed =>
      cases hit
      exact ⟨yes.1,yes.2.1,yes.2.2,rfl,h',changed,rfl⟩
    · cases hit
  · cases hit

def readX (s : Values.Text) (h : World) : Option (V × World) := do
  let (.normal v,t) ← Objects.get (hook s) h objId (key "x") objValue h.nodes.length | none
  return (v,t)

inductive Left where
  | constant (v : V)
  | access
  deriving Lean.ToExpr, Repr

def effect (s : Values.Text) (h : World) (left : Left) : Option (V × World) := do
  let (v,t) ← match left with
    | .constant v => some (v,h)
    | .access => readX s h
  if HTMLDDA.demand slot v .coalesce then readX s t else return (v,t)

theorem skipped (s h) {v} (keepLeft : HTMLDDA.nullish v = false) :
    effect s h (.constant v) = some (v,h) := by
  change (if HTMLDDA.nullish v then readX s h else some (v,h)) = _
  rw [keepLeft]
  rfl

theorem demanded (s h) : effect s h (.constant (.primitive .null)) = readX s h := rfl

theorem single {s h t} (ran : readX s h = some (.primitive (.text s),t)) :
    effect s h .access = some (.primitive (.text s),t) := by
  unfold effect
  simp only [ran]
  rfl

structure Count where
  left : Left
  expected : Nat
  deriving Lean.ToExpr, Repr

def steps (s : Values.Text) (h : World) : List Count → Option World
  | [] => some h
  | c :: cs => do
    let (_,t) ← effect s h c.left
    let v ← load t objId (key "count")
    guard (HTMLDDA.strict v (num c.expected))
    steps s t cs

inductive Checks (s : Values.Text) : World → List Count → World → Prop where
  | done : Checks s h [] h
  | next : effect s h c.left = some (a,t) → load t objId (key "count") = some v →
      HTMLDDA.strict v (num c.expected) = true → Checks s t cs u → Checks s h (c :: cs) u

theorem steps_checked {s h cs u} (ok : steps s h cs = some u) : Checks s h cs u := by
  induction cs generalizing h with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [steps] at ok
    obtain ⟨⟨a,t⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,found,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,yes,more⟩ := Assign.bind_some_iff.mp more
    exact .next ran found (GeneratorMeta.guarded yes) (ih more)

end JsProof.Test262.HTMLDDANullish
