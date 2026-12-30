import Test262GlobalHelperSites
import Test262CompletionsValue

/-!
Run each verifyProperty probe using the shared helper semantics. Its trial assignment restores writable data. Its deletion of a configurable property is permanent, including on a nonextensible global receiver. The final empty declaration preserves the last true completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalHelper
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V Reader piece literal same prevent)
open JsProof.Objects.Properties (Applied Fields define_iff)
open DescriptorScripts (Store normalObject verifyPresent)

inductive Data where
  | undef | zero
  deriving Repr, DecidableEq, Lean.ToExpr

def Data.value : Data → V
  | .undef => .undef
  | .zero => number 0

structure Claim where
  data : Option Data
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def requested : Category → Position → Claim
  | .function,_ => ⟨none,true,true,false⟩
  | .variable,.fresh => ⟨some .undef,true,true,false⟩
  | .variable,.configurable => ⟨some .zero,false,false,true⟩
  | .variable,.permanent => ⟨some .zero,false,false,false⟩

def Claim.literal (d : Claim) : Object :=
  let start := match d.data with
    | none => normalObject
    | some v => normalObject.put (key "value") (.fresh v.value)
  let field := fun (o : Object) name v => o.put (key name) (.fresh (.primitive (.flag v)))
  field (field (field start "writable" d.writable) "enumerable" d.enumerable)
    "configurable" d.configurable

def afterSlot (k : Category) (p : Position) :=
  if (requested k p).configurable then none else some (slot k p)

def Checked (k : Category) (p : Position) (d : Claim) :=
  let h := bound k p
  let t := result k p
  d = requested k p ∧
  verifyPresent h 2 p.slot (slot k p) d.literal false = some t ∧
  DescriptorScripts.enumerable h 2 p.slot = some d.enumerable ∧
  DescriptorScripts.writable h 2 p.slot = some (d.writable,h) ∧
  DescriptorScripts.configurable h 2 p.slot = some (d.configurable,t) ∧
  (t.node 2).bind (·.own p.slot) = afterSlot k p

theorem checked (k : Category) (p : Position) : Checked k p (requested k p) := by
  cases k <;> cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Visit (k : Category) (p : Position) (d : Claim) :=
  Issued k p ∧ Checked k p d

theorem visit_iff (k : Category) (p : Position) (d : Claim) :
    Visit k p d ↔ d = requested k p := by
  constructor
  · intro h;exact h.2.1
  · intro h;rw [h];exact ⟨issued ..,checked ..⟩

def Settled (k : Category) :=
  let g := final k
  (third k).node 2 = some g ∧ g.extensible = false ∧
  g.own Position.fresh.slot = some (slot k .fresh) ∧
  g.own Position.configurable.slot = afterSlot k .configurable ∧
  g.own Position.permanent.slot = some (slot k .permanent)

theorem settled (k : Category) : Settled k := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Program where
  category : Category
  freshClaim : Claim
  later : Option (Claim × Claim)
  deriving Repr, Lean.ToExpr

def approved (p : Program) : Bool :=
  let k := p.category
  decide (p.freshClaim = requested k .fresh) &&
    match p.later with
    | none => true
    | some (a,b) => decide (a = requested k .configurable ∧ b = requested k .permanent)

def completion (p : Program) :=
  let last := Completions.returned (.bool true)
  if p.later.isSome then last else Completions.append last Completions.empty

def Observed (strict : Bool) (p : Program) :=
  let k := p.category
  approved p = true ∧
  (TopLevel.Goal.script strict).thisValue 2 = .object 2 ∧
  Visit k .fresh p.freshClaim ∧
  completion p = Completions.returned (.bool true) ∧
  match p.later with
  | none => True
  | some (a,b) => Prepared k ∧ Visit k .configurable a ∧ Visit k .permanent b ∧ Settled k

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  have checks := Bool.and_eq_true_iff.mp ok
  refine ⟨ok,rfl,(visit_iff ..).mpr (of_decide_eq_true checks.1),?_,?_⟩
  · unfold completion;cases p.later <;> rfl
  have rest := checks.2
  cases h : p.later with
  | none => trivial
  | some ds =>
    obtain ⟨a,b⟩ := ds
    rw [h] at rest
    obtain ⟨d,e⟩ := of_decide_eq_true rest
    exact ⟨prepared _,(visit_iff ..).mpr d,(visit_iff ..).mpr e,settled _⟩

end JsProof.Test262.GlobalHelper
