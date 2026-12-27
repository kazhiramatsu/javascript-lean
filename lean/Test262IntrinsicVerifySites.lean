import Test262IntrinsicVerifySyntax

/-!
Resolve the selected slot independently of the descriptor literal,
the typeof comparison, and the presence of further assertions. A method's
own name and length use the same entry as the method. Well-known symbol
values and symbol-keyed methods have different address spaces.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Tag where
  | function
  | object
  | symbol

def Tag.answer : Tag → V
  | .function => str "function"
  | .object => str "object"
  | .symbol => str "symbol"

inductive Slot where
  | direct
  | name (entry : Properties.Method)
  | length (entry : Properties.Method)

structure Site where
  tag : Tag
  mutable : Bool
  slot : Slot

def pathTag (x : IntrinsicType.Path) : Option Tag :=
  match IntrinsicType.lookup x with
  | some (.function _) => some .function
  | some .object => some .object
  | some .symbol => some .symbol
  | _ => none

def Target.info : Target → Option (Tag × Bool)
  | .symbolic name k => do
    guard (decide (key "Symbol" ≠ key name))
    match name,k with
    | "Function","hasInstance" => some (.function,false)
    | "RegExp","matchAll" | "String","iterator" => some (.function,true)
    | _,_ => none
  | .path x => do
    let tag ← pathTag x
    let mutability := match x with
      | .field name k => !(k == "prototype" || (name == "Symbol" && IntrinsicType.wellKnown k))
      | _ => true
    return (tag,mutability)

def Target.methodAddress : Target → Option IntrinsicOwn.Address
  | .path (.field x k) => some ⟨[x],k⟩
  | .path (.member x k) => some ⟨[x,"prototype"],k⟩
  | _ => none

def Target.method (src : Target) : Option Properties.Method := do
  let a ← src.methodAddress
  let some ⟨m,.method⟩ := IntrinsicOwn.methodAt a | none
  return m

theorem method_known {src : Target} {m : Properties.Method} (ok : src.method = some m) :
    ∃ a, src.methodAddress = some a ∧ m ∈ a.table ∧ m.locate a.statement = some .method := by
  rw [Target.method] at ok
  obtain ⟨a,found,ok⟩ := unpack ok
  cases hit : IntrinsicOwn.methodAt a with
  | none => rw [hit] at ok; cases ok
  | some p =>
    rw [hit] at ok
    obtain ⟨e,f⟩ := p
    cases f with
    | method =>
      cases ok
      have entry := IntrinsicOwn.method_registered hit
      exact ⟨a,found,entry.1,entry.2⟩
    | _ => cases ok

def siteAt (src : Target) (select : Selection) : Option Site := do
  let (tag,mutable) ← src.info
  match select with
  | .direct => return ⟨tag,mutable,.direct⟩
  | .name | .length =>
    let .function := tag | none
    let m ← src.method
    match select with
    | .name => return ⟨.function,mutable,.name m⟩
    | .length => return ⟨.function,mutable,.length m⟩
    | .direct => none

def Program.site (p : Program) := siteAt p.target p.selection

theorem same_site {p q : Program} (source : p.target = q.target)
    (select : p.selection = q.selection) : p.site = q.site := by
  rw [Program.site,Program.site,source,select]

def Slot.safe : Slot → Bool
  | .direct => true
  | .name m | .length m => m.decodes && decide (m.length ≤ 2^53)

def Slot.raw : Slot → V → V
  | .direct,v => v
  | .name m,_ => Properties.Site.original ⟨m,.name⟩ 0
  | .length m,_ => Properties.Site.original ⟨m,.length⟩ 0

def Slot.trial : Slot → V
  | .direct => str "unlikelyValue"
  | .name m => Properties.Site.trial ⟨m,.name⟩
  | .length m => Properties.Site.trial ⟨m,.length⟩

def Site.writable (s : Site) : Bool :=
  match s.slot with
  | .direct => s.mutable
  | _ => false

def Site.configurable (s : Site) : Bool :=
  match s.slot with
  | .direct => s.mutable
  | _ => true

def Site.descriptor (s : Site) (v : V) : Descriptor :=
  .data (s.slot.raw v) s.writable false s.configurable
end JsProof.Test262.IntrinsicVerify
