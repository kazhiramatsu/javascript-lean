import Test262BufferTargetRequest

/-!
The valid Number expressions reach allocation. Resource refusal is the only source of RangeError here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferLimit
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


inductive Amount where
  | seven | largest
  deriving Repr, DecidableEq, Lean.ToExpr

def Amount.value : Amount → Nat
  | .seven => BufferTarget.large
  | .largest => 2^53 - 1

def Amount.evaluate : Amount → Option Number
  | .seven => Compound.BinaryArithmetic.product (.ofNat 7) (.ofNat 1125899906842624)
  | .largest => Compound.BinaryArithmetic.sum (.ofNat (2^53)) (Number.ofNat 1).negate

theorem Amount.exact (m : Amount) :
    m.evaluate = some (.ofNat m.value) := by
  cases m with
  | seven => exact BufferTarget.seven_pib
  | largest => kernel_rfl

theorem Amount.index (m : Amount) : DataViews.toIndex (.ofNat m.value) = .ok m.value := by
  apply DataViews.index_natural
  cases m <;> decide

structure Program where
  shared : Bool
  option : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.length (p : Program) (x : Amount) : Nat :=
  if p.option then 0 else x.value

def Program.limit (p : Program) (x : Amount) : Option Nat :=
  if p.option then some x.value else none

def Program.request (p : Program) (x : Amount) : Build.Request :=
  BufferTarget.args p.shared .intrinsic
    (if p.option then .fields 0 x.value else .single x.value)

def Program.case (p : Program) (x : Amount) : BufferBuild.Case :=
  ⟨p.request x,.error .range⟩

def Program.tests (p : Program) : BufferBuild.Program := [p.case .seven,p.case .largest]

def before (p : Program) (x : Amount) : State :=
  let h := setup (p.request x)
  mark (if p.option then mark h .getMax else h) .getPrototype

def reached (p : Program) (x : Amount) : State :=
  let t := ((before p x).allocate {prototype := some 4}).2
  mark t (.allocate (requested p.shared (p.length x) (p.limit x)) (p.limit x))

def instanceSlots (p : Program) (x : Amount) : Slots :=
  if p.shared then .shared (p.length x) (p.limit x) else .array (p.length x) (p.limit x)

def fresh (p : Program) (x : Amount) : Fresh :=
  ⟨(before p x).nodes.length,4,instanceSlots p x⟩

theorem room (p : Program) (x : Amount) :
    p.length x ≤ (p.limit x).getD (p.length x) ∧
    (p.limit x).getD (p.length x) < 2^53 := by
  have fits : x.value < 2^53 := by cases x <;> decide
  obtain ⟨s,opt⟩ := p
  cases opt with
  | false => exact ⟨Nat.le_refl _,fits⟩
  | true => exact ⟨Nat.zero_le _,fits⟩

theorem well_sized (p : Program) (x : Amount) :
    Slots.create p.shared (p.length x) (p.limit x) = some (instanceSlots p x) := by
  rw [Slots.create,ite_eq_left (room p x)]
  rfl

theorem number_index (r : Build.Request) (m : Amount) (s : State) :
    convert r (.primitive (.number (.ofNat m.value))) s = some (.ok m.value,s) := by
  change Build.index _ s = _
  rw [Build.index,m.index]

def intermediate (p : Program) (x : Amount) : State :=
  if p.option then mark (setup (p.request x)) .getMax else setup (p.request x)

theorem length_ok (p : Program) (x : Amount) :
    convert (p.request x) ((p.request x).length.value 0) (setup (p.request x)) =
      some (.ok (p.length x),setup (p.request x)) := by
  obtain ⟨s,opt⟩ := p
  cases opt with
  | false => exact number_index _ x _
  | true => rfl

theorem limit_ok (p : Program) (x : Amount) :
    maxOption (p.request x) (setup (p.request x)) =
      some (.ok (p.limit x),intermediate p x) := by
  obtain ⟨s,opt⟩ := p
  cases opt with
  | false => rfl
  | true =>
    let p : Program := ⟨s,true⟩
    change next (convert (p.request x) (.primitive (.number (.ofNat x.value))) (intermediate p x))
      (fun n t => some (.ok (some n),t)) = _
    rw [number_index]
    rfl

theorem before_host (p : Program) (x : Amount) (h : Host) :
    create h (p.request x) = allocate h p.shared (p.length x) (p.limit x) 4 (before p x) := by
  have present : (p.request x).target ≠ .absent := by
    obtain ⟨s,opt⟩ := p
    cases opt <;> intro eq <;> cases eq
  rw [create]
  dsimp only
  rw [ite_eq_right present,length_ok]
  change next (maxOption (p.request x) (setup (p.request x))) (choose h (p.request x) (p.length x)) = _
  rw [limit_ok]
  change choose h (p.request x) (p.length x) (p.limit x) (intermediate p x) = _
  rw [choose,ite_eq_left (room p x).1]
  obtain ⟨s,opt⟩ := p
  cases opt <;> rfl

theorem response (p : Program) (x : Amount) (h : Host) :
    create h (p.request x) =
      match h p.shared (p.length x) (p.limit x) with
      | none => none
      | some true => some (.ok (fresh p x),reached p x)
      | some false => some (.error .range,reached p x) := by
  rw [before_host,allocate]
  dsimp only
  cases h p.shared (p.length x) (p.limit x) with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true => rw [well_sized]; rfl

theorem order (p : Program) (x : Amount) :
    (reached p x).extra = (if p.option then [.getMax] else []) ++
      [.getPrototype,.allocate (requested p.shared (p.length x) (p.limit x)) (p.limit x)] := by
  obtain ⟨s,opt⟩ := p
  cases opt <;> rfl

end JsProof.Test262.BufferLimit
