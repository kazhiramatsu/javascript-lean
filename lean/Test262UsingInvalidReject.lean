import Test262ResourceMachine
import ObjectResourceSuspend
import Test262GeneratorMetaRealm

/-!
GetDisposeMethod for ordinary data properties and non-null primitives. The trace distinguishes the first lookup from the optional fallback, including an undefined method versus a present non-callable method. No callback can be entered after these failures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (hooks marker)

inductive Bad where
  | bool (value : Bool)
  | one
  | string
  | symbol
  deriving Lean.ToExpr, DecidableEq, Repr

def Bad.value : Bad → V
  | .bool b => flag b
  | .one => num 1
  | .string => str "object"
  | .symbol => .symbol 2

inductive Member where
  | nullish (undefined : Bool)
  | invalid (v : Bad)
  deriving Lean.ToExpr, DecidableEq, Repr

def Member.value : Member → V
  | .nullish true => .undef
  | .nullish false => .primitive .null
  | .invalid v => v.value

inductive Input where
  | primitive (v : Bad)
  | vacant
  | object (symbol : Resources.Kind) (entry : Member)
  deriving Lean.ToExpr, DecidableEq, Repr

def Input.freshSymbol : Input → Bool
  | .primitive .symbol | .object _ (.invalid .symbol) => true
  | _ => false

def Input.place (x : Input) (h : World) : V × World :=
  match x with
  | .primitive v => (v.value,h)
  | .vacant =>
    let (i,h) := h.allocate ResourceStack.plain
    (.object i,h)
  | .object k entry =>
    let o := ResourceStack.plain.put (.symbol (marker k)) (.fresh entry.value)
    let (i,h) := h.allocate o
    (.object i,h)

theorem primitive (k : Resources.Kind) (x : Bad) {S : Type} (l : Resources.Lookup S)
    (h : Resources.State S) : Resources.select l k x.value h = some (.typeError,h) := by
  cases x <;> rfl

inductive Denied (k : Resources.Kind) (h : World) : V → Prop where
  | lower (x : Bad) : Denied k h x.value
  | first (i : Nat) :
      Resources.Fetched (hooks k) k i h (.typeError,h) → Denied k h (.object i)
  | absent (i : Nat) : k = .sync →
      Resources.Fetched (hooks k) k i h (.normal none,h) → Denied k h (.object i)
  | missing (i : Nat) : k = .async →
      Resources.Fetched (hooks k) .async i h (.normal none,h) →
      Resources.Fetched (hooks k) .sync i h (.normal none,h) → Denied k h (.object i)
  | second (i : Nat) : k = .async →
      Resources.Fetched (hooks k) .async i h (.normal none,h) →
      Resources.Fetched (hooks k) .sync i h (.typeError,h) → Denied k h (.object i)

theorem Denied.sound {k h v} (failed : Denied k h v) :
    Resources.select (hooks k) k v h = some (.typeError,h) := by
  cases failed with
  | lower x => exact primitive ..
  | first _ bad => exact Resources.bad_method bad
  | absent _ sync miss =>
    cases sync
    rw [Resources.select,Resources.method,Resources.fetch_iff.mpr miss];rfl
  | missing _ async miss fallback | second _ async miss fallback =>
    cases async
    rw [Resources.select,Resources.method,Resources.fetch_iff.mpr miss]
    simp only [Option.bind_eq_bind,Option.bind_some,Resources.fetch_iff.mpr fallback]
    rfl

def inspect (k : Resources.Kind) (h : World) (i : Nat) : Bool :=
  match Resources.fetch (hooks k) k i h with
  | some (.typeError,_) => true
  | some (.normal none,t) =>
    match k with
    | .sync => true
    | .async =>
      match Resources.fetch (hooks k) .sync i t with
      | some (.typeError,_) | some (.normal none,_) => true
      | _ => false
  | _ => false

def failed (k : Resources.Kind) (x : Input) (h : World) : Bool :=
  match x with
  | .primitive _ => true
  | .vacant | .object .. =>
    match x.place h with
    | (.object i,t) => inspect k t i
    | _ => false

theorem stays {k s i h c t} (f : Resources.fetch (hooks k) s i h = some (c,t)) : t = h := by
  obtain ⟨⟨r,u⟩,o,last⟩ := unpack f
  cases last
  obtain ⟨found,_,act⟩ := get_iff.mpr o
  generalize found.map Found.descriptor = field at act
  generalize eq : (r,t) = pair at act
  have same : pair.2 = h := by
    cases act with
    | getter => exact ResourceStack.unchanged k h _ _ []
    | _ => rfl
  subst pair
  exact same

theorem inspected {k h i} (ok : inspect k h i = true) : Denied k h (.object i) := by
  unfold inspect at ok
  cases f : Resources.fetch (hooks k) k i h with
  | none => rw [f] at ok;cases ok
  | some out =>
    obtain ⟨r,t⟩ := out
    cases stays f
    cases r with
    | typeError => exact .first _ (Resources.fetch_iff.mp f)
    | throwValue => rw [f] at ok;cases ok
    | normal v =>
      cases v with
      | some => rw [f] at ok;cases ok
      | none =>
        cases k with
        | sync => exact .absent _ rfl (Resources.fetch_iff.mp f)
        | async =>
          rw [f] at ok
          dsimp only at ok
          cases g : Resources.fetch (hooks .async) .sync i h with
          | none => rw [g] at ok; cases ok
          | some out =>
            obtain ⟨c,t⟩ := out
            cases stays g
            cases c with
            | typeError => exact .second _ rfl (Resources.fetch_iff.mp f) (Resources.fetch_iff.mp g)
            | throwValue => rw [g] at ok;cases ok
            | normal m =>
              cases m
              · exact .missing _ rfl (Resources.fetch_iff.mp f) (Resources.fetch_iff.mp g)
              · rw [g] at ok; cases ok

theorem rejected {k x h} (ok : failed k x h = true) :
    Denied k (x.place h).2 (x.place h).1 := by
  cases x with
  | primitive v => exact .lower v
  | vacant | object => exact inspected ok

end JsProof.Test262.UsingInvalid
