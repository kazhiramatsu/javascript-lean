import Test262StringPatternLoan
import NumberOverflow

/-! The literal is read as an unsigned integer of at most twenty
decimal digits. Its receiver is the rounded binary64 value. Passing
a Boolean to Object produces a Boolean wrapper. The empty Boolean
construction initializes [[BooleanData]] to false. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPatternBorrow
open Objects
open StringScripts (World)
open Values (Number)
open Values.Binary64
open RegExpMatch (Lookup)
open PrimitiveHome (key)

def rounded (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def Rounded (n : Nat) :=
  (Number.ofNat n).isFinite = true ∧
    (Number.ofNat n).finiteUnits =
      some (false,if n = 0 then 0 else significand n * 2^(n.log2+1022))

theorem quantized {n} (small : n < 10^20) : Rounded n := by
  have finite : n < overflowThreshold := Nat.lt_trans small (by decide)
  refine ⟨(Number.finite_natural _).mpr finite,?_⟩
  by_cases hz : n = 0
  · subst n;rfl
  · have fit := (integer_finite n).mpr finite
    rw [Number.ofNat,Number.fromMagnitude,dite_eq_left (integer_bound n),Number.finiteUnits,
      ite_eq_left fit,integer_units hz (Nat.lt_trans small (by decide)),ite_eq_right hz]

inductive Box where
  | boolean
  | object (b : Bool)
  deriving Lean.ToExpr

def Box.value : Box → Bool
  | .boolean => false
  | .object b => b

def Box.reads : Box → List Lookup
  | .boolean => [⟨RegExpIterator.globalId,key "Boolean",.object booleanId⟩,
     ⟨booleanId,key "prototype",.object 7⟩]
  | .object _ => [⟨RegExpIterator.globalId,key "Object",.object objectId⟩]

def wrapper (x : Box) := StringScripts.simple (.boxed (.datum (.flag x.value))) initial

theorem wrapped (x : Box) :
    ∃ i t, wrapper x = some (.object i,t) ∧ initial.node i = none ∧
      t.node i = some (StringScripts.proto 7) ∧
      t.extra.wrappers = (i,.primitive (.flag x.value)) :: initial.extra.wrappers :=
  ⟨_,_,rfl,initial.allocate_fresh (StringScripts.proto 7),
    initial.node_allocate (StringScripts.proto 7),rfl⟩

inductive Input where
  | number (pat : RegExpSyntax.Literal) (pos : Option Nat) (n : Nat)
  | box (x : Box)
  deriving Lean.ToExpr

def atIndex (pos : Option Nat) := pos.map StringPatternCursor.Position.fixed

def prepare (m : Method) : Input → Option (Frame × World)
  | .number pat pos n => do
    guard (decide (n < 10^20))
    let (r,h) := StringPattern.create pat initial
    let (_,t) ← StringPatternCursor.put h r.context.id [] (atIndex pos)
    guard (RegExpMatch.resolve t numbers)
    let u ← install t numberProto m
    return (⟨rounded n,numberProto,some r⟩,u)
  | .box x => do
    guard (RegExpMatch.resolve initial x.reads)
    let (.object i,t) ← wrapper x | none
    let u ← install t i m
    return (⟨.object i,i,none⟩,u)

inductive Prepared (m : Method) : Input → Frame → World → Prop where
  | number : StringPattern.Created pat initial r h →
      StringPatternCursor.Written h r.context.id [] (atIndex pos) k t →
      Rounded n → RegExpMatch.Resolved t numbers → Installed t numberProto m u →
      Prepared m (.number pat pos n) ⟨rounded n,numberProto,some r⟩ u
  | box : RegExpMatch.Resolved initial x.reads → wrapper x = some (.object i,t) →
      Installed t i m u → Prepared m (.box x) ⟨.object i,i,none⟩ u

theorem prepared (ok : prepare m x = some (f,u)) : Prepared m x f u := by
  cases x with
  | number pat pos n =>
    rw [prepare] at ok
    obtain ⟨_,small,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,updated,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨_,found,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp tail
    cases done
    exact .number (StringPattern.created pat initial) (StringPatternCursor.written updated)
      (quantized (of_decide_eq_true (GeneratorMeta.guarded small)))
      (RegExpMatch.resolved (GeneratorMeta.guarded found)) (installed set)
  | box =>
    rw [prepare] at ok
    obtain ⟨_,found,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨v,t⟩,built,tail⟩ := Assign.bind_some_iff.mp tail
    cases v with
    | object =>
      obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp tail
      cases done
      exact .box (RegExpMatch.resolved (GeneratorMeta.guarded found)) built (installed set)
    | _ => cases tail

end JsProof.Test262.StringPatternBorrow
