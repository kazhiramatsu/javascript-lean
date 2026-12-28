import Test262IntlAPI
import Test262IntrinsicVerifyRead
import Test262DataProbe

/-!
ECMA-402 namespace and prototype data. Test eligibility through the same
constructor inventory as ordinary method properties. A constructor link
can be tested with or without an explicit identity comparison.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSurface
open Objects
open GeneratorMeta (V key str ascii)
open IntrinsicVerify (Fields Expected)

def family (x : String) :=
  IntlAPI.constructors.any (fun m => decide (m.key = x))

theorem registered {x} (ok : family x = true) :
    ∃ c, c ∈ IntlAPI.constructors ∧ c.key = x := by
  simpa only [family,List.any_eq_true,decide_eq_true_eq] using ok

inductive Site where
  | member (ctor : String)
  | prototype (ctor : String)
  | back (ctor : String)
  | tag (ctor : Option String)
  deriving Lean.ToExpr

def Site.admitted : Site → Bool
  | .member x | .prototype x | .back x | .tag (some x) => family x
  | .tag none => true

def Site.attr : Site → Key
  | .member x => key x
  | .prototype _ => key "prototype"
  | .back _ => key "constructor"
  | .tag _ => .symbol 0

def Site.writable : Site → Bool
  | .member _ | .back _ => true
  | _ => false

def Site.configurable : Site → Bool
  | .prototype _ => false
  | _ => true

def label : Option String → Values.Text
  | none => ascii "Intl"
  | some x => ascii "Intl." ++ ascii x

def Site.old (s : Site) (id : ObjectId) : V :=
  match s with
  | .tag host => .primitive (.text (label host))
  | _ => .object id

def Site.slot (s : Site) (id : ObjectId) : DataProbe.Slot :=
  ⟨s.attr,s.old id,s.writable,s.configurable⟩

theorem different (s : Site) (id) : s.old id ≠ DataProbe.trial := by
  cases s with
  | tag h => cases h <;> intro h <;> cases h
  | _ => intro h; cases h

structure Program where
  site : Site
  expected : Fields
  deriving Lean.ToExpr

def agrees : Site → Expected → Bool
  | .member _,.self | .back _,.self | .back _,.absent | .prototype _,.absent => true
  | .tag host,.literal v => Properties.same v (.primitive (.text (label host)))
  | _,_ => false

def check (p : Program) : Bool :=
  p.site.admitted && decide (p.expected.writable = p.site.writable) &&
    !p.expected.enumerable && decide (p.expected.configurable = p.site.configurable) &&
    agrees p.site p.expected.value

def Matches (p : Program) : Prop :=
  p.site.admitted = true ∧ p.expected.writable = p.site.writable ∧
    p.expected.enumerable = false ∧ p.expected.configurable = p.site.configurable ∧
    ∀ id, (p.expected.value = .self → p.site.old id = .object id) ∧
      ∀ v, p.expected.value = .literal v → v = p.site.old id

theorem expected {s want} (ok : agrees s want = true) (id : ObjectId) :
    (want = .self → s.old id = .object id) ∧
      ∀ v, want = .literal v → v = s.old id := by
  constructor
  · intro h
    cases h
    cases s <;> first | rfl | cases ok
  · intro v h
    cases h
    cases s with
    | tag h => exact (Properties.same_iff _ _).mp ok
    | _ => cases ok

theorem matches_check {p : Program} (ok : check p = true) : Matches p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,expected ok.2⟩

end JsProof.Test262.IntlSurface
