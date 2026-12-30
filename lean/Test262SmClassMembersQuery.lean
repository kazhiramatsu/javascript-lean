import Test262SmClassMembersInstall
import Test262SmClassMembersRead
import Test262IntrinsicOwnMaterialize

/-!
Ordinary data lookup, the legacy getter with its real receiver, and descriptor materialization remain separate. Selecting an accessor reads a fresh descriptor's field without invoking the accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassMembers
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration

def dataFn (h : Store) (i : Nat) (k : Key) : Option Nat := do
  let .object f ← Indexed.read h i k | none
  pure f

theorem dataFn_iff {h i k f} :
    dataFn h i k = some f ↔ Indexed.read h i k = some (.object f) := by
  constructor
  · intro ok
    obtain ⟨v,got,done⟩ := unpack ok
    cases v <;> cases done
    exact got
  · intro hit; exact repack hit rfl

def legacy : Calls Unit := fun g recv args h =>
  match g,recv,args with
  | 12,.object i,[] =>
    match h.node i with
    | none => (.typeError,h)
    | some o => (.normal (o.prototype.elim (.primitive .null) .object),h)
  | _,_,_ => (.typeError,h)

theorem invokes {h : Store} {x o p} (hit : h.node x = some o) (proto : o.prototype = some p) :
    legacy 12 (.object x) [] h = (.normal (.object p),h) := by
  unfold legacy
  simp only [hit,proto]
  rfl

-- GlobalDeclarationInstantiation allocates the helper before the class
-- only in the names script. The instance script has no such declaration.
def named := FunctionNew.ordinary start "name" 3
def ctor (x : Option Nat) := (if x.isSome then start else named.2).nodes.length + 1

theorem sites : named.1 = 15 ∧ ctor none = 17 ∧ (∀ x, ctor (some x) = 15) :=
  ⟨rfl,rfl,fun _ => rfl⟩

def locate (h : Store) (x : Option Nat) : Owner → Option Nat
  | .constructor => some (ctor x)
  | .prototype => dataFn h (ctor x) (key "prototype")
  | .instance => x
  | .legacy => do
    let i ← x
    let (.normal (.object p),_) ← Objects.get legacy h i (key "__proto__") (.object i) h.nodes.length | none
    pure p

theorem unchanged {h x d out} (ok : Read legacy h x d out) : out.2 = h := by
  cases ok <;> try rfl
  unfold legacy
  split <;> try rfl
  split <;> rfl

theorem reached {h : Store} {x p} (ok : locate h x .legacy = some p) :
    ∃ i, x = some i ∧ Get legacy h i (key "__proto__") (.object i)
      h.nodes.length (.normal (.object p),h) := by
  obtain ⟨i,given,ok⟩ := unpack ok
  obtain ⟨⟨o,t⟩,ran,done⟩ := unpack ok
  cases o with
  | normal v =>
    cases v <;> cases done
    have run := get_iff.mpr ran
    have kept : t = h := by
      obtain ⟨_,_,read⟩ := run
      exact unchanged read
    cases kept
    exact ⟨i,given,run⟩
  | _ => cases done

def part (isGet : Bool) : IntrinsicOwn.Part :=
  if isGet then .getter else .setter

def access (h : Store) (i : Nat) (k : Key) (b : Bool) : Option (Nat × Store) := do
  let (.normal (.object j),u) ← IntrinsicOwn.getOwnDescriptor h i 0 k | none
  let f ← dataFn u j (part b).key
  pure (f,u)

def Access (h : Store) (i : Nat) (k : Key) (b : Bool) (f : Nat) (t : Store) :=
  ∃ j, IntrinsicOwn.getOwnDescriptor h i 0 k = some (.normal (.object j),t) ∧
    Indexed.read t j (part b).key = some (.object f)

theorem access_iff {h i k b f t} : access h i k b = some (f,t) ↔ Access h i k b f t := by
  constructor
  · intro ok
    obtain ⟨⟨v,_⟩,hit,run⟩ := unpack ok
    cases v with
    | normal x =>
      cases x with
      | object j =>
        obtain ⟨_,data,done⟩ := unpack run
        cases done
        exact ⟨j,hit,dataFn_iff.mp data⟩
      | _ => cases run
    | _ => cases run
  · rintro ⟨_,hit,data⟩; exact repack hit (repack (dataFn_iff.mpr data) rfl)

theorem Access.fresh {h i k b f t} (ok : Access h i k b f t) :
    ∃ o d j, h.node i = some o ∧ o.own k = some d ∧
      IntrinsicOwn.Fresh h t 0 j d ∧ j ≠ i ∧
      (∀ call, Get call t j (part b).key (.object j) t.nodes.length (.normal (.object f),t)) := by
  obtain ⟨j,hit,data⟩ := ok
  obtain ⟨o,node,done⟩ := unpack hit
  cases own : o.own k with
  | none => rw [own] at done;cases done
  | some d =>
    rw [own] at done
    cases done
    have fresh := IntrinsicOwn.created h 0 d
    exact ⟨o,d,_,node,own,fresh,fresh.distinct node,Indexed.get_data data⟩

def select (h : Store) (x : Option Nat) (q : Probe) : Option (Nat × Store) := do
  let i ← locate h x q.owner
  match q.accessor with
  | none => pure (← dataFn h i (.string q.property),h)
  | some b => access h i (.string q.property) b

def Selected (h : Store) (x : Option Nat) (q : Probe) (f : Nat) (t : Store) :=
  ∃ i, locate h x q.owner = some i ∧
    match q.accessor with
    | none => Indexed.read h i (.string q.property) = some (.object f) ∧ t = h
    | some b => Access h i (.string q.property) b f t

theorem select_iff {h x q f t} : select h x q = some (f,t) ↔ Selected h x q f t := by
  constructor
  · intro ok
    obtain ⟨i,owner,ok⟩ := unpack ok
    refine ⟨i,owner,?_⟩
    cases byField : q.accessor with
    | none =>
      rw [byField] at ok
      obtain ⟨_,hit,done⟩ := unpack ok
      cases done
      exact ⟨dataFn_iff.mp hit,rfl⟩
    | some b => rw [byField] at ok;exact access_iff.mp ok
  · rintro ⟨i,owner,via⟩
    refine repack owner ?_
    cases byField : q.accessor with
    | none => rw [byField] at via;exact repack (dataFn_iff.mpr via.1) (by rw [via.2]; rfl)
    | some b => rw [byField] at via;exact access_iff.mpr via

end JsProof.Test262.SmClassMembers
