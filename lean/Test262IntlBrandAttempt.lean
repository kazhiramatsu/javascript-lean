import Test262IntlBrandRealm

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBrand
open Objects
open GeneratorMeta (key ascii num flag str V)
open IntrinsicOwn (HasSlot Reads)
open Objects.Iteration

/- The argument list for Function.prototype.call is evaluated after
   reading the callee. Each execution of {} and {years: 2} allocates
   its own object. There is one Symbol() expression in the list. -/
inductive Input where
  | undefined | null | truth | string | symbol | one | object | constructor | prototype
  deriving DecidableEq, Lean.ToExpr

def inputs := [Input.undefined,.null,.truth,.string,.symbol,.one,.object,.constructor,.prototype]

abbrev Store := Heap Unit

def Input.evaluate (h : Store) : Input → V × Store
  | .undefined => (.undef,h)
  | .null => (.primitive .null,h)
  | .truth => (flag true,h)
  | .string => (str "",h)
  | .symbol => (.symbol Symbols.firstFree,h)
  | .one => (num 1,h)
  | .object => let (j,t) := h.allocate plain; (.object j,t)
  | .constructor => (.object r.ctor,h)
  | .prototype => (.object r.holder,h)

def constructorRead (s : Site) (h : Store) :=
  decide (Indexed.read h r.root (key s.owner) = some (.object r.ctor))

def prototypeRead (s : Site) (h : Store) :=
  constructorRead s h && decide (Indexed.read h r.ctor (key "prototype") = some (.object r.holder))

def Input.available (s : Site) (h : Store) : Input → Bool
  | .constructor => constructorRead s h
  | .prototype => prototypeRead s h
  | _ => true

def Input.Readable (s : Site) (h : Store) (x : Input) : Prop :=
  ∀ call : Calls Unit,
    (x = .constructor ∨ x = .prototype → Get call h r.root (key s.owner) (.object r.root)
      h.nodes.length (.normal (.object r.ctor),h)) ∧
    (x = .prototype → Get call h r.ctor (key "prototype") (.object r.ctor)
      h.nodes.length (.normal (.object r.holder),h))

theorem readable {s h} {x : Input} (ok : x.available s h = true) : x.Readable s h := by
  intro call
  constructor
  · rintro (eq|eq) <;> subst x
    · exact Indexed.get_data (of_decide_eq_true ok) call
    · change prototypeRead s h = true at ok
      rw [prototypeRead,Bool.and_eq_true] at ok
      exact Indexed.get_data (of_decide_eq_true ok.1) call
  · intro eq; subst x
    change prototypeRead s h = true at ok
    rw [prototypeRead,Bool.and_eq_true] at ok
    exact Indexed.get_data (of_decide_eq_true ok.2) call

def duration := plain.put (key "years") (.fresh (num 2))

def args (years : Bool) (h : Store) : List V × Store :=
  if years then let (i,t) := h.allocate duration; ([.object i],t) else ([],h)

theorem freshArguments (h : Store) :
    let (x,t) := Input.object.evaluate h
    let (a,u) := args true t
    ∃ i j, x = .object i ∧ a = [.object j] ∧ i ≠ j ∧ h.node i = none ∧
      t.node i = some plain ∧ t.node j = none ∧ u.node i = some plain ∧
      HasSlot u j (key "years") (.fresh (num 2)) := by
  let t := (h.allocate plain).2
  have first := h.node_allocate plain
  refine ⟨_,_,rfl,rfl,?_,h.allocate_fresh plain,first,t.allocate_fresh duration,
    Heap.allocate_preserves first duration,⟨_,t.node_allocate duration,Object.own_put _ _ _⟩⟩
  intro eq
  have bad := t.allocate_fresh duration
  change (h.allocate plain).1 = (t.allocate duration).1 at eq
  rw [← eq] at bad
  cases first.symm.trans bad

variable {s : Site} {years : Bool} {slots : Intl.Slots} {xs : List Input} {h t : Store}

def sequence (s : Site) (years : Bool) (slots : Intl.Slots) :
    List Input → Store → Option Store
  | [],start => some start
  | x :: rest,start => do
    guard (loads s start && x.available s start)
    let (receiver,u) := x.evaluate start
    let (_,v) := args years u
    guard (!Intl.initialized slots s.owner receiver)
    sequence s years slots rest v

inductive Sequence (s : Site) (years : Bool) (slots : Intl.Slots) :
    List Input → Store → Store → Prop where
  | nil {h : Store} : Sequence s years slots [] h h
  | step {h t : Store} {xs : List Input} {x : Input} : Loaded s h → x.Readable s h →
      x.evaluate h = (self,u) → args years u = (a,v) →
      Intl.Rejects slots s.owner self a v →
      Sequence s years slots xs v t → Sequence s years slots (x :: xs) h t

theorem executed (ok : sequence s years slots xs h = some t) : Sequence s years slots xs h t := by
  induction xs generalizing h with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [sequence] at ok
    obtain ⟨_,check,tail⟩ := Assign.bind_some_iff.mp ok
    have valid : loads s h = true ∧ x.available s h = true := by
      by_cases b : (loads s h && x.available s h) = true
      · rw [Bool.and_eq_true] at b; exact b
      · simp [guard,b] at check
    dsimp only at tail
    obtain ⟨_,bad,rest⟩ := Assign.bind_some_iff.mp tail
    have denied : Intl.initialized slots s.owner (x.evaluate h).1 = false := by
      cases e : Intl.initialized slots s.owner (x.evaluate h).1 with
      | false => rfl
      | true => simp [guard,e] at bad
    exact .step (loaded valid.1) (readable valid.2) rfl rfl (Intl.reject denied) (ih rest)

end JsProof.Test262.IntlBrand
