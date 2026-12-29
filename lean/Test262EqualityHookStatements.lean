import Test262EqualityHookCompare

/-!
The closed receiver, value and argument observations use Test262 SameValue on the projected primitives and ordinary identities. The only reachable thrown object is a fresh Test262Error. TypeError is a distinct completion. The two empty primitive constructors preserve their internal data in separate fresh wrappers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityHook
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Key)
open AnnexProperty (allowed permit)

inductive Return where
  | plain
  | number
  | string
  | literal (a : Atom)
  deriving Lean.ToExpr

def remember (s : State) (id : ObjectId) (v : V) :=
  {s with data := (id,v)::s.data}

def box (h : World) (parent : ObjectId) (v : V) : Option (V × World) := do
  let (.normal id,t) ← Objects.Assign.freshBox (fun _ => some parent) remember h v | none
  pure (.object id,t)

theorem box_fresh (made : box h parent v = some pair) :
    ∃ id o, pair.1 = .object id ∧ h.node id = none ∧ pair.2.node id = some o ∧
      pair.2.extra.data = (id,v)::h.extra.data := by
  obtain ⟨⟨c,t⟩,created,done⟩ := unpack made
  obtain ⟨id,o,_,norm,fresh,hit,saved,_⟩ := Objects.Assign.freshBox_effect created
  change c = .normal id at norm
  subst c; cases done
  exact ⟨id,o,rfl,fresh,hit,congrArg State.data saved⟩

def rhs (h : World) : Return → Option (V × World)
  | .plain =>
    let (id,t) := h.allocate blank
    some (.object id,t)
  | .number => box h 4 (num 0)
  | .string => box h 5 (str "")
  | .literal a => some (a.value,h)

def assigned (v : V) (h : World) : World := {h with extra.ret := v}

theorem fresh_return (made : rhs h r = some (v,t)) (object : ∀ a, r ≠ .literal a) :
    ∃ i o, v = .object i ∧ h.node i = none ∧ t.node i = some o ∧
      (assigned v t).extra.ret = .object i := by
  cases r with
  | literal a => exact False.elim (object a rfl)
  | plain =>
    cases made
    exact ⟨_,_,rfl,h.allocate_fresh blank,h.node_allocate blank,rfl⟩
  | number | string =>
    obtain ⟨i,o,eq,fresh,hit,_⟩ := box_fresh made
    exact ⟨i,o,eq,fresh,hit,eq⟩

inductive Expect where
  | normal (b : Bool)
  | typeError
  | testError
  | ignore
  deriving Lean.ToExpr

def accepts : Expect → Answer → Bool
  | .normal want,(.normal b,_) => decide (b = want)
  | .typeError,(.typeError,_) => true
  | .testError,(.throwValue (.object e),t) => decide (t.node e = some error)
  | .ignore,(.normal _,_) => true
  | _,_ => false

theorem throwable (ok : accepts .testError out = true) :
    ∃ e, out.1 = .throwValue (.object e) ∧ out.2.node e = some error := by
  obtain ⟨c,t⟩ := out
  cases c with
  | normal | typeError => cases ok
  | throwValue v =>
    cases v with
    | primitive | symbol => cases ok
    | object i => exact ⟨i,rfl,of_decide_eq_true ok⟩

inductive Check where
  | count (n : Nat)
  | receiver
  | length (n : Nat)
  | first (s : Text)
  deriving Lean.ToExpr

def inspect (h : World) (k : Key) (expected : V) : Option World := do
  let i ← h.extra.arguments
  let (.normal value,t) ← Objects.get getter h i k (.object i) 1 | none
  guard (value = expected)
  pure t

def Inspected (h : World) (k : Key) (expected : V) (t : World) :=
  ∃ i, h.extra.arguments = some i ∧ Objects.Get getter h i k (.object i) 1 (.normal expected,t)

theorem inspect_iff : inspect h k expected = some t ↔ Inspected h k expected t := by
  constructor
  · intro ok
    obtain ⟨i,arg,more⟩ := unpack ok
    obtain ⟨⟨c,u⟩,hit,rest⟩ := unpack more
    cases c with
    | throwValue | typeError => cases rest
    | normal v =>
      obtain ⟨_,same,last⟩ := unpack rest
      cases allowed same
      cases last
      exact ⟨i,arg,Objects.get_iff.mpr hit⟩
  · rintro ⟨i,arg,hit⟩
    exact repack arg (repack (Objects.get_iff.mp hit) (repack (permit rfl) rfl))

def verify (h : World) : Check → Option World
  | .count n => if h.extra.count = n then some h else none
  | .receiver => if h.extra.thisVal = target then some h else none
  | .length n => inspect h (key "length") (num n)
  | .first s => inspect h (Objects.Assign.indexKey 0) (.primitive (.text s))

inductive Verified (h : World) : Check → World → Prop where
  | count : h.extra.count = n → Verified h (.count n) h
  | receiver : h.extra.thisVal = target → Verified h .receiver h
  | length : Inspected h (key "length") (num n) t → Verified h (.length n) t
  | first : Inspected h (Objects.Assign.indexKey 0) (.primitive (.text s)) t →
      Verified h (.first s) t

theorem verify_iff : verify h field = some t ↔ Verified h field t := by
  constructor
  · intro ok
    cases field with
    | count =>
      rw [verify] at ok
      split at ok
      next eq => cases ok; exact .count eq
      next => cases ok
    | receiver =>
      rw [verify] at ok
      split at ok
      next eq => cases ok; exact .receiver eq
      next => cases ok
    | length => exact .length (inspect_iff.mp ok)
    | first => exact .first (inspect_iff.mp ok)
  · intro ok
    cases ok with
    | count eq | receiver eq => rw [verify,ite_eq_left eq]
    | length hit | first hit => exact inspect_iff.mpr hit

end JsProof.Test262.EqualityHook
