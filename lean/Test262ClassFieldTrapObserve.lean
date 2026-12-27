import Test262ClassFieldTrapThrow

/-!
The get trap is absent. Instance reads therefore use the actual target
and the proxy receiver. The compareArray oracle reads the saved object
itself, not a code standing for any object or for a proxy.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

open Objects.Enumerate (create Created created)
open ClassStatic (factory)
open ClassFieldKeys (matchesAt Equal)

def read (r : Route) (h : World) (a : Access) : Option Unit := do
  guard (decide (ObjectBox.lookup h "t" = some (.object r.receiver)))
  guard (decide (ObjectBox.read h r.handler (key "get") = some .undef))
  let (.normal val,_) ← Proxies.get r.dispatch plain.calls h r.receiver
    (key a.property) (.object r.receiver) | none
  guard (decide (val = .primitive a.expected))

def reads (r : Route) (h : World) : List Access → Option Unit
  | [] => some ()
  | a::xs => do
    read r h a
    reads r h xs

def Access.holds (r : Route) (h : World) (a : Access) : Prop :=
  ObjectBox.lookup h "t" = some (.object r.receiver) ∧
  ObjectBox.read h r.handler (key "get") = some .undef ∧
  ∃ t, Get plain.calls h r.target (key a.property) (.object r.receiver) h.nodes.length
    (.normal (.primitive a.expected),t) ∧ t = h

inductive ReadAll (r : Route) (h : World) : List Access → Prop where
  | nil : ReadAll r h []
  | cons {a : Access} {xs : List Access} :
      a.holds r h → ReadAll r h xs → ReadAll r h (a::xs)

variable {h t : World} {r : Route} {a : Access} {xs : List Access}

theorem stays {desc out self} (ok : Objects.Read plain.calls h self desc out) : out.2 = h := by
  cases ok <;> rfl

theorem read_iff (different : r.target ≠ r.receiver) :
    read r h a = some () ↔ a.holds r h := by
  constructor
  · intro ok
    obtain ⟨_,target,ok⟩ := unpack ok
    obtain ⟨_,absent,ok⟩ := unpack ok
    obtain ⟨⟨result,t⟩,got,ok⟩ := unpack ok
    cases result with
    | normal val =>
      have noGet := of_decide_eq_true (guarded absent)
      rw [receiver_read different noGet] at got
      rw [of_decide_eq_true (guarded ok)] at got
      have fact := get_iff.mpr got
      refine ⟨of_decide_eq_true (guarded target),noGet,_,fact,?_⟩
      obtain ⟨_,_,hit⟩ := fact
      exact stays hit
    | _ => cases ok
  · rintro ⟨target,noGet,_,got,_⟩
    refine repack (x := ()) (by rw [decide_eq_true target];rfl)
      (repack (x := ()) (by rw [decide_eq_true noGet];rfl) ?_)
    rw [receiver_read different noGet]
    exact repack (get_iff.mp got) (by
      change guard (decide (Objects.Value.primitive a.expected = .primitive a.expected) = true) = some ()
      rw [decide_eq_true (Eq.refl _)];rfl)

theorem reads_iff (different : r.target ≠ r.receiver) :
    reads r h xs = some () ↔ ReadAll r h xs := by
  constructor
  · intro ok
    induction xs with
    | nil => exact .nil
    | cons _ _ ih =>
      obtain ⟨_,step,done⟩ := unpack ok
      exact .cons ((read_iff different).mp step) (ih done)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih => exact repack ((read_iff different).mpr first) ih

def values (target : ObjectId) (xs : List Expected) : List V :=
  xs.map fun x => match x with
    | .literal d => .primitive d
    | .target => .object target

def compare (r : Route) (h : World) (xs : List Expected) : Option World := do
  guard (decide (ObjectBox.lookup h "expectedTarget" = some (.object r.target)))
  let .object i ← ObjectBox.lookup h "arr" | none
  guard (h.extra.arrays.contains i)
  let a ← h.node i
  let vs := values r.target xs
  let (_,t) ← create factory h vs
  guard (decide (vs.length ≤ Arrays.maxLength))
  guard (decide (Arrays.lengthOf a = some (vs.length,true)))
  guard (matchesAt a 0 vs)
  return t

def Compared (r : Route) (h : World) (xs : List Expected) (t : World) : Prop :=
  ObjectBox.lookup h "expectedTarget" = some (.object r.target) ∧
  ∃ i j, ObjectBox.lookup h "arr" = some (.object i) ∧
    h.extra.arrays.contains i = true ∧ Created factory h (values r.target xs) j t ∧ Equal t i j

theorem compared {vs : List Expected} (ok : compare r h vs = some t) : Compared r h vs t := by
  obtain ⟨_,target,ok⟩ := unpack ok
  obtain ⟨v,ref,ok⟩ := unpack ok
  cases v with
  | primitive | symbol => cases ok
  | object i =>
    obtain ⟨_,array,ok⟩ := unpack ok
    obtain ⟨a,node,ok⟩ := unpack ok
    obtain ⟨⟨j,_⟩,built,ok⟩ := unpack ok
    obtain ⟨_,bounded,ok⟩ := unpack ok
    obtain ⟨_,len,ok⟩ := unpack ok
    obtain ⟨_,dense,done⟩ := unpack ok
    cases done
    have right := created built
    obtain ⟨b,found,_,length,_⟩ := right.length
    refine ⟨of_decide_eq_true (guarded target),i,j,ref,guarded array,right,?_,a,b,_,
      right.preserves node,found,of_decide_eq_true (guarded len),length,?_⟩
    · intro eq
      cases eq
      cases node.symm.trans right.fresh
    · intro u hu
      have small := Nat.lt_of_lt_of_le hu (of_decide_eq_true (guarded bounded))
      obtain ⟨_,here,element⟩ := right.index u small
      cases Option.some.inj (found.symm.trans here)
      have actual := ClassFieldKeys.index (guarded dense) hu
      rw [Nat.zero_add] at actual
      exact actual.trans element.symm
end JsProof.Test262.ClassFieldTrap
