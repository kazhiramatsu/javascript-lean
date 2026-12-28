import Test262KeyedValidNaNRead
import Test262StringInteger

/-!
Bindings for independent key experiments. A Number-only power expression
may evaluate to any Number. The proof quantifies over the entire choice
function. Fresh identities suffice for the opaque object and Symbol inputs.
Typed arrays can only read earlier arguments of their own content type.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Alloc where
  | plain | array | function | arrow | classExpr | map | set | weakMap | weakSet | weakRefObject
  deriving Repr, Lean.ToExpr

inductive View where
  | int32 | uint32 | bigInt64 | bigUint64
  deriving Repr, Lean.ToExpr

def View.big : View → Bool
  | .bigInt64 | .bigUint64 => true
  | _ => false

inductive Init where
  | data (d : Datum)
  | bigInt (s : Text)
  | power (x y d : Nat)
  | symbol (s : Text)
  | alloc (kind : Alloc)
  | typed (kind : View) (first second : String)
  deriving Repr, Lean.ToExpr

structure Declaration where
  name : String
  init : Init
  deriving Repr, Lean.ToExpr

inductive Slot where
  | known (v : V)
  | numeric (n : Nat)
  deriving Repr, Lean.ToExpr

abbrev Choices := Nat → Number
abbrev Scope := List (String × Slot)

def Slot.value (choose : Choices) : Slot → V
  | .known v => v
  | .numeric n => .primitive (.number (choose n))

def Slot.compatible (big : Bool) : Slot → Bool
  | .known (.primitive (.big _)) => big
  | .known (.primitive (.number _)) | .numeric _ => !big
  | _ => false

def Compatible (big : Bool) : V → Prop
  | .primitive (.big _) => big = true
  | .primitive (.number _) => big = false
  | _ => False

def read (g : Scope) (x : String) : Option Slot :=
  (g.find? (fun p => decide (p.1 = x))).map Prod.snd

def prepare (g : Scope) : Init → Option Slot
  | .data d => some (.known (.primitive d))
  | .bigInt s => do return .known (.primitive (.big (← BigIntText.parse s)))
  | .power .. => some (.numeric g.length)
  | .symbol _ => some (.known (.symbol g.length))
  | .alloc _ => some (.known (.object g.length))
  | .typed k x y => do
    let a ← read g x
    let b ← read g y
    guard (a.compatible k.big && b.compatible k.big)
    return .known (.object g.length)

inductive Initialized (choose : Choices) (g : Scope) : Init → V → Prop
  | data : Initialized choose g (.data d) (.primitive d)
  | bigInt : BigIntText.Literal s z → Initialized choose g (.bigInt s) (.primitive (.big z))
  | power : Initialized choose g (.power x y d) (.primitive (.number (choose g.length)))
  | symbol : Initialized choose g (.symbol s) (.symbol g.length)
  | alloc : Initialized choose g (.alloc k) (.object g.length)
  | typed : read g x = some a → read g y = some b →
      Compatible k.big (a.value choose) → Compatible k.big (b.value choose) →
      Initialized choose g (.typed k x y) (.object g.length)

def novel (g : Scope) (x : String) := Realm.available x && (read g x).isNone

def extend (g : Scope) (d : Declaration) : Option Scope := do
  guard (novel g d.name)
  let v ← prepare g d.init
  return (d.name,v)::g

def declarations (g : Scope) : List Declaration → Option Scope
  | [] => some g
  | d::ds => do declarations (← extend g d) ds

inductive Bound (choose : Choices) : Scope → List Declaration → Scope → Prop
  | done : Bound choose g [] g
  | next : Realm.available d.name = true → read g d.name = none →
      Initialized choose g d.init (v.value choose) →
      Bound choose ((d.name,v)::g) ds t → Bound choose g (d::ds) t

variable {s : Slot} {b : Bool} {g t : Scope} {e : Init} {ds : List Declaration}

theorem compatible (ok : Slot.compatible b s = true) (choose : Choices) :
    Compatible b (s.value choose) := by
  cases s with
  | numeric => cases b <;> first | rfl | cases ok
  | known v =>
    cases v with
    | primitive d => cases d <;> cases b <;> first | rfl | cases ok
    | _ => cases ok

theorem prepare_sound (ok : prepare g e = some s) (choose : Choices) :
    Initialized choose g e (s.value choose) := by
  cases e with
  | data => cases ok;exact .data
  | power => cases ok;exact .power
  | symbol => cases ok;exact .symbol
  | alloc => cases ok;exact .alloc
  | bigInt =>
    obtain ⟨_,parsed,done⟩ := unpack ok
    cases done;exact .bigInt (BigIntText.parse_iff.mp parsed)
  | typed =>
    obtain ⟨_,a,more⟩ := unpack ok
    obtain ⟨_,b,more⟩ := unpack more
    obtain ⟨_,types,done⟩ := unpack more
    cases done
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (guarded types)
    exact .typed a b (compatible left choose) (compatible right choose)

theorem declared (ok : declarations g ds = some t) (choose : Choices) :
    Bound choose g ds t := by
  induction ds generalizing g with
  | nil => cases ok;exact .done
  | cons d ds ih =>
    obtain ⟨_,first,rest⟩ := unpack ok
    obtain ⟨_,fresh,more⟩ := unpack first
    obtain ⟨_,made,done⟩ := unpack more
    cases done
    obtain ⟨available,new⟩ := Bool.and_eq_true_iff.mp (guarded fresh)
    exact .next available (Option.isNone_iff_eq_none.mp new) (prepare_sound made choose) (ih rest)
end JsProof.Test262.KeyedValid
