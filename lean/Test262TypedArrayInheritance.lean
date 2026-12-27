import Test262TypedArrayInheritanceRead

/-! The projected intrinsic heap is unchanged by these helper callbacks.
Check the key once and prove it for every selected element type, including
the helper's optional Float16Array branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TypedArrayInheritance
open Objects TypedArrays TypedArrayBrands TypedArrayFamily

private def sameMethod (d : Descriptor) : Option Subject → Bool
  | none => true
  | some rhs =>
    match d with
    | .data (.object mid) true false true =>
        decide (shared rhs.side rhs.key = some (.data (.object mid) true false true))
    | _ => false

inductive Identity : Descriptor → Option Subject → Prop where
  | skip : Identity d none
  | same {mid : ObjectId} : shared rhs.side rhs.key = some (.data (.object mid) true false true) →
      Identity (.data (.object mid) true false true) (some rhs)

private theorem same_iff {d : Descriptor} {rhs : Option Subject} :
    sameMethod d rhs = true ↔ Identity d rhs := by
  constructor
  · intro yes
    cases rhs with
    | none => exact .skip
    | some rhs =>
      cases d with
      | accessor => cases yes
      | data value w e c =>
        cases value with
        | primitive => cases yes
        | symbol => cases yes
        | object mid =>
          cases w <;> cases e <;> cases c <;>
            first | exact .same (of_decide_eq_true yes) | cases yes
  · intro ok
    cases ok with
    | skip => rfl
    | same found => exact decide_eq_true found

def Callback.check (c : Callback) : Bool :=
  match field c.subject.side c.subject.key with
  | some _ => c.present && c.identity.isNone
  | none => match shared c.subject.side c.subject.key with
    | none => false
    | some d => !c.present && sameMethod d c.identity

inductive Selected : Callback → Prop where
  | own : field sub.side sub.key = some k → Selected ⟨sub,true,none⟩
  | parent : field sub.side sub.key = none → shared sub.side sub.key = some d →
      Identity d rhs → Selected ⟨sub,false,rhs⟩

theorem selected_iff {c : Callback} : c.check = true ↔ Selected c := by
  constructor
  · obtain ⟨sub,present,alias⟩ := c
    intro ok
    unfold Callback.check at ok
    dsimp only at ok
    cases found : field sub.side sub.key with
    | some k =>
      rw [found] at ok
      cases present <;> cases alias <;> first | cases ok; exact .own found | cases ok
    | none =>
      rw [found] at ok
      cases hit : shared sub.side sub.key with
      | none => rw [hit] at ok;cases ok
      | some d =>
        rw [hit] at ok
        cases present with
        | true => cases ok
        | false => exact .parent found hit (same_iff.mp ok)
  · intro ok
    cases ok with
    | own hit => unfold Callback.check;dsimp only;rw [hit];rfl
    | parent miss found eq =>
      unfold Callback.check
      dsimp only
      rw [miss,found]
      exact same_iff.mpr eq

-- hasOwnProperty does not invoke an inherited getter. A data method used
-- in the optional preceding equality is read with the original receiver.
def Callback.Holds (cb : Callback) (kind : Element) : Prop :=
  let s := cb.subject.side
  let key := cb.subject.key
  let k := TypedArrayProperties.propertyKey key
  let h := projection kind s key
  let id := address s kind
  h.node id = some (holderNode kind s key) ∧
  ((holderNode kind s key).own k).isSome = cb.present ∧
  (cb.present = false → ∃ d, Search h id k 2 (some ⟨s.parent,d⟩)) ∧
  (∀ rhs, cb.identity = some rhs → ∃ method,
    (parentNode rhs.side rhs.key).own (TypedArrayProperties.propertyKey rhs.key) =
      some (.data (.object method) true false true) ∧
    ∀ call : Calls Unit, Get call h id k (.object id) 2 (.normal (.object method),h))

theorem Selected.holds {cb : Callback} (ok : Selected cb) (kind : Element) :
    cb.Holds kind := by
  cases ok with
  | own hit =>
    refine ⟨holder_node _ _ _,?_,(fun bad => by cases bad),(fun _ bad => by cases bad)⟩
    dsimp only
    rw [own_key,presence,hit];rfl
  | parent miss found identity =>
    refine ⟨holder_node _ _ _,?_,fun _ => ⟨_,inherited miss found kind⟩,?_⟩
    · dsimp only
      rw [own_key,presence,miss];rfl
    · cases identity with
      | skip => intro _ bad;cases bad
      | same other =>
        intro rhs someEq
        cases someEq
        exact ⟨_,(shared_key _ _).trans other,method_read miss found kind⟩

def check : Program → Bool
  | .link _ target expected => decide (target.parent = expected.parent)
  | .helper _ cb => cb.check

inductive Verified : Program → Prop where
  | link : (∀ key, (holderNode kind target key).prototype = some expected.parent) →
      Verified (.link kind target expected)
  | helper : Selected cb → (∀ f : Features, f.direct = [.passthrough]) →
      (∀ enabled, Visits cb.Holds (family.elements enabled)) →
      Verified (.helper family cb)

theorem verified_iff {program : Program} : check program = true ↔ Verified program := by
  constructor
  · intro ok
    cases program with
    | link kind target expected =>
      have eq : target.parent = expected.parent := of_decide_eq_true ok
      exact .link (fun key => (prototype_link kind target key).trans (congrArg some eq))
    | helper group cb =>
      have selected := selected_iff.mp ok
      exact .helper selected Features.only_passthrough
        (fun _ => visits_iff.mpr (fun kind _ => selected.holds kind))
  · intro ok
    cases ok with
    | link eq =>
      have l := eq (.named "name")
      rw [prototype_link] at l
      exact decide_eq_true (Option.some.inj l)
    | helper yes _ _ => exact selected_iff.mpr yes

theorem Verified.visits_each {family : Family} {cb : Callback}
    (ok : Verified (.helper family cb)) (kind : Element)
    (mem : family.contains kind = true) : cb.Holds kind := by
  cases ok with
  | helper _ _ steps =>
    exact visits_iff.mp (steps true) kind ((family.admitted kind true).mpr ⟨mem,.inl rfl⟩)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ Verified body

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens} {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified_iff.mp ok⟩

end JsProof.Test262.TypedArrayInheritance
