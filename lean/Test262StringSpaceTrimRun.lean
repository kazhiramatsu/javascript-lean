import Test262StringSpaceTrimRealm

/-! Only text literal and variable operands are accepted by the
reader. The variable is rechecked in each incoming heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSpaceTrim
open Objects
open Values (Text)
open StringScripts (World getter)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringTrim (locate located examine examined Trimmed)

def line (n : String) (s : Text) (h : World) (r : Row) : Option World := do
  guard ((binding n s).check h)
  let (input,u) ← StringPlus.chain (some s) h (r.first.getD s) r.rest
  let subject := Objects.Value.primitive (.text input)
  let t ← locate trim u subject
  examine StringCalls.ops t subject r.want

def Successful (n : String) (s : Text) (h : World) (r : Row) (w : World) :=
  (binding n s).Read h ∧ ∃ input u t,
    StringPlus.Linked (some s) h (r.first.getD s) r.rest input u ∧
    StringMethodLoan.Resolved trim u (.primitive (.text input)) t ∧
    Trimmed StringCalls.ops t (.primitive (.text input)) r.want w

theorem successful (ok : line n s h r = some w) : Successful n s h r w := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨input,u⟩,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨t,e,f⟩ := Assign.bind_some_iff.mp d
  exact ⟨RegExpMatch.Lookup.read (GeneratorMeta.guarded a),input,u,t,
    StringPlus.linked c,located e,examined f⟩

def rows (n : String) (s : Text) (h : World) : List Row → Option World
  | [] => some h
  | r::rest => do rows n s (← line n s h r) rest

inductive Ran (n : String) (s : Text) : World → List Row → World → Prop
  | done : Ran n s h [] h
  | more : Successful n s h r t → Ran n s t rest u → Ran n s h (r::rest) u

theorem ran (ok : rows n s h rs = some u) : Ran n s h rs u := by
  induction rs generalizing h with
  | nil => cases ok;exact .done
  | cons r rest ih =>
    rw [rows] at ok
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    exact .more (successful a) (ih b)

def run (p : Program) : Option World := do
  let (s,h) ← init p.name p.units
  rows p.name s h p.rows

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  Properties.Method.mk ["String","prototype"] "trim" "trim" 0 ∈ Properties.standard "String" ∧
  ∃ s h u, Ready p.name p.units s h ∧ Ran p.name s h p.rows u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some u =>
    obtain ⟨⟨s,h⟩,a,b⟩ := Assign.bind_some_iff.mp hit
    exact ⟨StringTrim.intrinsic,s,h,u,ready a,ran b⟩

end JsProof.Test262.StringSpaceTrim
