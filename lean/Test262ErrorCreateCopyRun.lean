import Test262ErrorCreateCopyRealm

/-!
The program adds its own enumerable descriptor after the forEach.
Creation.run allocates a new object with the supplied prototype,
collects descriptors, and commits. The own-property observation checks
the inherited method identity as well as the actual own descriptor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ErrorCreateCopy
open Objects Values
open Objects.Properties (Field defineProperty)
open EnumerateOwnFlag (fresh)
open ErrorReceiverBag (V Memory Events key values number handler)

def literal (n : Nat) :=
  (values n).put Field.enumerable.key (.fresh (.primitive (.flag true)))

def add (p : Program) (h : Memory) : Option Memory := do
  match p.kind with
  | .getter _ =>
    let (.normal v,t) ← defineProperty .object (handler 20) h 4
      (.object 17) p.k (.object 21) | none
    guard (decide (v = .object 17))
    return t
  | .assign n =>
    let (i,m) := h.allocate (literal n)
    PlainReceiver.wrote ArraySize.inert m 17 p.k (.object i) 4

def Added (p : Program) (h t : Memory) : Prop :=
  match p.kind with
  | .getter _ => defineProperty .object (handler 20) h 4 (.object 17) p.k (.object 21) =
      some (.normal (.object 17),t)
  | .assign n => ∃ i m, h.allocate (literal n) = (i,m) ∧
      Set ArraySize.inert m 17 p.k (.object i) (.object 17) 4 (.normal true,t)

theorem added {p h t} (ok : add p h = some t) : Added p h t := by
  unfold add at ok
  unfold Added
  cases alt : p.kind with
  | getter b =>
    rw [alt] at ok
    obtain ⟨⟨result,u⟩,applied,ok⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal val =>
      obtain ⟨v,ok⟩ := DescriptorScripts.guard_then.mp ok
      rw [of_decide_eq_true v] at applied
      cases ok
      exact applied
    | _ => cases ok
  | assign n =>
    rw [alt] at ok
    exact ⟨_,_,rfl,PlainReceiver.wrote_iff.mp ok⟩

def Layout.log : Layout → Events
  | .accessor first => [(.object (if first then 24 else 25),false)]
  | _ => []

def Mode.log (k : Mode) (l : Layout) : Events :=
  match k with
  | .getter b => (.object 17,b)::l.log
  | .assign _ => l.log

def Mode.entry : Mode → Descriptor
  | .getter _ => .data (.primitive .undef) false false false
  | .assign n => .data (number n) false true false

def observe (p : Program) (l : Layout) : Option Bool := do
  let h ← prepare p l
  let u ← add p h
  let (parent,m) := u.allocate fresh
  let (.normal (.object i),t) ← Creation.run (handler 20) m (some parent) (some 17) | none
  let o ← t.node i
  return decide (search t i (key "hasOwnProperty") 4 =
      some (some ⟨0,.data (.object 18) true false true⟩)) &&
    decide (o.prototype = some parent) && decide ((o.own p.k).isSome = p.owned) &&
    decide (o.own p.k = some p.kind.entry) && decide (o.own (key "stack") = none) &&
    decide (o.own (key "message") = none) && decide (t.extra = p.kind.log l)

def checkAt (p : Program) (l : Layout) := decide (observe p l = some true)

def check (p : Program) :=
  checkAt p .ordinary && checkAt p (.data true) && checkAt p (.data false) &&
    checkAt p (.accessor true) && checkAt p (.accessor false)

end JsProof.Test262.ErrorCreateCopy
