import Test262IntlTargetChoose

/-!
Each assignment, argument collection, reflected construction and assertion is checked before the next assignment. Replacing the expected foreign prototype by the corresponding local prototype is refuted for every non-object input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service)
open ConstructorRealm (protoKey)

def compare (s : Service) (h : Store) (p : ObjectId) : Expect → Bool
  | .supplied => resolves h target protoKey (.object p)
  | .intrinsic foreign family =>
    decide (s = family ∧ p = choose (home foreign)) && linked foreign family h

def Compared (s : Service) (h : Store) (p : ObjectId) : Expect → Prop
  | .supplied => Has h target protoKey (.object p)
  | .intrinsic foreign family =>
    (s = family ∧ p = choose (home foreign)) ∧ Linked foreign family h

theorem compared {s h p expected} (ok : compare s h p expected = true) :
    Compared s h p expected := by
  cases expected with
  | supplied => exact resolved ok
  | intrinsic =>
    rw [compare,Bool.and_eq_true] at ok
    exact ⟨of_decide_eq_true ok.1,linked_ok ok.2⟩

def buildOne (foreign : Bool) (s : Service) (h : Store) (x : Item) : Option Store := do
  let input := incoming h x.value
  let changed ← update input.2 input.1
  guard (linked false s changed)
  let a := arguments changed x.request
  guard (present a.staged.2 input.1)
  let (.normal _,t) ← Intl.construct (operations foreign) choose s x.request target a.staged.2 | none
  guard (compare s t (destination foreign input.1) x.expected)
  return t

structure Built (foreign : Bool) (s : Service) (h : Store) (x : Item) (t : Store) : Prop where
  trace : let input := incoming h x.value
    ∃ changed id, Objects.Set IntlConstruction.calls input.2 target protoKey input.1
      (.object target) 1 (.normal true,changed) ∧
      Linked false s changed ∧
      Product foreign s x.request (arguments changed x.request) input.1 id t ∧
      Compared s t (destination foreign input.1) x.expected

theorem built {foreign s h x t} (ok : buildOne foreign s h x = some t) :
    Built foreign s h x t := by
  obtain ⟨changed,assigned,ok⟩ := unpack ok
  obtain ⟨_,object,ok⟩ := unpack ok
  obtain ⟨_,seen,ok⟩ := unpack ok
  obtain ⟨⟨status,u⟩,made,ok⟩ := unpack ok
  cases status with
  | typeError | throwValue => cases ok
  | normal i =>
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    exact ⟨changed,i,updated assigned,linked_ok (guarded object),
      product (short changed x.request) (guarded seen) made,compared (guarded same)⟩

theorem wrongRealm {s h x t family} (ok : Built true s h x t)
    (nonobject : ∀ i, (incoming h x.value).1 ≠ .object i) :
    x.expected ≠ .intrinsic false family := by
  intro mistake
  obtain ⟨_,_,_,_,_,matched⟩ := ok.trace
  rw [mistake] at matched
  have eq : destination true (incoming h x.value).1 = choose (home false) := matched.1.2
  apply differs nonobject
  cases tag : (incoming h x.value).1 with
  | object i => exact False.elim (nonobject i tag)
  | primitive | symbol => rw [tag] at eq;exact eq

def run (foreign : Bool) (s : Service) (h : Store) : List Item → Option Store
  | [] => some h
  | x::rest => do run foreign s (← buildOne foreign s h x) rest

inductive Runs (foreign : Bool) (s : Service) : Store → List Item → Store → Prop where
  | done : Runs foreign s h [] h
  | more : Built foreign s h x u → Runs foreign s u rest t → Runs foreign s h (x::rest) t

theorem runs {foreign s h xs t} (ok : run foreign s h xs = some t) : Runs foreign s h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x rest ih =>
    obtain ⟨_,one,rest⟩ := unpack ok
    exact .more (built one) (ih rest)

def verify (remote : Bool) (p : Program) :=
  decide (p.source.foreign = remote) && !p.commands.isEmpty &&
    (run remote p.service (start remote p.service) p.commands).isSome

def Passed (remote : Bool) (p : Program) :=
  p.source.foreign = remote ∧ p.commands ≠ [] ∧ Installed remote p.service ∧
  ∃ t, Runs remote p.service (start remote p.service) p.commands t

theorem verified {remote p} (ok : verify remote p = true) : Passed remote p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1.1,?_,installed _ _,?_⟩
  · intro eq
    rw [eq] at ok
    cases ok.1.2
  · cases r : run remote p.service (start remote p.service) p.commands with
    | none => rw [r] at ok;cases ok.2
    | some t => exact ⟨_,runs r⟩

end JsProof.Test262.IntlTarget
