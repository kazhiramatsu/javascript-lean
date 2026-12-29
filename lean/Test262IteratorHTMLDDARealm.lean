import Test262IteratorHTMLDDAScript

/-! Project the dedicated Script host onto one branded identity and
a frozen, null-prototype $262. Arrays hold the actual values. Only
the designated callback's normal result is consumed as a Boolean. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorHTMLDDA
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response root arrayProto stuck)
open IteratorInputs (callback)
open IteratorForeign (access Read read)
open Assignment.Closing (Hooks)

def branded : Object := {prototype := some root}
def slot := IteratorRows.initial.nodes.length
def hostId := slot + 1
def host : Object := {extensible := false,properties :=
  [(key "IsHTMLDDA",.data (.object slot) false true false)]}
def initial := ((IteratorRows.initial.allocate branded).2.allocate host).2

theorem setup :
    IteratorRows.initial.allocate branded = (slot,(IteratorRows.initial.allocate branded).2) ∧
    (IteratorRows.initial.allocate branded).2.allocate host = (hostId,initial) ∧
    slot ≠ callback ∧ hostId ≠ slot := by
  exact ⟨rfl,rfl,by decide,by decide⟩

def literal (h : Memory) (xs : List V) : Option (ObjectId × Memory) := do
  let a ← Arrays.literal (some arrayProto) (xs.map some)
  return h.allocate a

def Literal (h : Memory) (xs : List V) (i : ObjectId) (t : Memory) := ∃ a,
  Arrays.literal (some arrayProto) (xs.map some) = some a ∧ h.allocate a = (i,t)

theorem allocated {h xs i t} (ok : literal h xs = some (i,t)) : Literal h xs i t := by
  obtain ⟨a,array,made⟩ := Assign.bind_some_iff.mp ok
  exact ⟨a,array,Option.some.inj made⟩

abbrev Names := List (String × V)

def eval (bound : Names) (h : Memory) : Atom → Option (V × Memory)
  | .primitive p => some (.primitive p,h)
  | .array => do
    let (i,t) ← literal h []
    return (.object i,t)
  | .object =>
    let (i,t) := h.allocate {prototype := some root}
    some (.object i,t)
  | .host => do
    guard (access h hostId (key "IsHTMLDDA") (.object slot))
    return (.object slot,h)
  | .binding x => do return (← bound.lookup x,h)

inductive Evaluates (bound : Names) (h : Memory) : Atom → V → Memory → Prop where
  | primitive : Evaluates bound h (.primitive p) (.primitive p) h
  | array : Literal h [] i t → Evaluates bound h .array (.object i) t
  | object : h.allocate {prototype := some root} = (i,t) → Evaluates bound h .object (.object i) t
  | hostRead : Read h hostId (key "IsHTMLDDA") (.object slot) →
      Evaluates bound h .host (.object slot) h
  | binding : bound.lookup x = some v → Evaluates bound h (.binding x) v h

theorem evaluated {bound h a v t} (ok : eval bound h a = some (v,t)) :
    Evaluates bound h a v t := by
  cases a <;> unfold eval at ok
  · cases ok; exact .primitive
  · obtain ⟨⟨i,t⟩,array,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .array (allocated array)
  · cases ok; exact .object rfl
  · obtain ⟨_,got,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .hostRead (read (guarded got))
  · obtain ⟨_,got,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .binding got

def consume (h : Memory) (self : V) (args : List V) : Response :=
  match IteratorGuest.invoke .identity h self args with
  | (.normal v,t) => (.normal (HTMLDDA.predicate slot v),t)
  | out => out

def ops (b : IteratorMapped.Base) : Hooks Cell :=
  ⟨fun fn self args h =>
    if fn = callback then consume h self args
    else if fn = slot then (HTMLDDA.call h args).getD (stuck h)
    else (IteratorMapped.sourceCall b h fn self args).getD (stuck h),
   fun h fn => decide (fn = slot) || IteratorInputs.hooks.callable h fn⟩

theorem arrow (b h v n) :
    IteratorGuest.invoke .identity h .undef [v,Iteration.Eager.index n] = (.normal v,h) ∧
    HTMLDDA.Returned (ops b) slot callback v n h v h := by
  refine ⟨rfl,?_⟩
  unfold HTMLDDA.Returned ops
  dsimp only
  rw [ite_eq_left (show callback = callback from rfl)]
  rfl

theorem next {b : IteratorMapped.Base} {h out}
    (array : b.limit = none)
    (ok : IteratorMapped.sourceCall b h IteratorStream.arrayNext (.object b.source) [] = some out) :
    IteratorMapped.advance b.source h = some out := by
  obtain ⟨_,_,run⟩ := Assign.bind_some_iff.mp ok
  rw [array] at run
  obtain ⟨_,_,step⟩ := Assign.bind_some_iff.mp run
  exact step

end JsProof.Test262.IteratorHTMLDDA
