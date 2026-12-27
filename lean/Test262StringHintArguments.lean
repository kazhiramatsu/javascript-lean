import Test262StringGate
import Test262StringMember

/-! Closed operands of String. Number performs primitive conversion,
Boolean uses truthiness, and Array distinguishes the single numeric
length case. All wrappers are allocated in the same projected realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint
open Objects
open StringScripts (World State codec)
open Values (Text Datum)
open StringCoercion (Frame)

inductive Argument where
  | literal (d : Datum)
  | numeric (d : Option Datum)
  | boolean (d : Option Datum)
  | array (items : List Datum)
  | binding (name : String)
  deriving Lean.ToExpr

def number : Option Datum → Option Datum
  | none => some (.number .posZero)
  | some d => do
    let .normal n ← codec.asNumber (.primitive d) | none
    return .number n

def boolean (v : Option Datum) := Datum.flag (v.getD .undef).truth

def box (h : World) (d : Datum) : Option (Objects.Value × World) := do
  let ⟨.normal i,t,_⟩ ← Boxing.run StringCreation.boxes h .construct (.primitive d) | none
  return (.object i,t)

def prepare (h : World) : Argument → Option (Objects.Value × World)
  | .literal d => some (.primitive d,h)
  | .numeric d => (number d).bind (box h)
  | .boolean d => box h (boolean d)
  | .array xs => StringCalls.array xs h
  | .binding name => do return (← h.extra.read name,h)

def Boxed (h : World) (d : Datum) (v : Objects.Value) (t : World) :=
  ∃ i events, v = .object i ∧
    Boxing.Executes StringCreation.boxes h .construct (.primitive d) ⟨.normal i,t,events⟩

theorem boxed (ok : box h d = some (v,t)) : Boxed h d v t := by
  obtain ⟨⟨c,u,log⟩,read,done⟩ := Assign.bind_some_iff.mp ok
  cases c <;> cases done
  exact ⟨_,_,rfl,Boxing.run_iff.mp read⟩

inductive Prepared (h : World) : Argument → Objects.Value → World → Prop where
  | literal : Prepared h (.literal d) (.primitive d) h
  | numeric : number input = some d → Boxed h d v t → Prepared h (.numeric input) v t
  | boolean : Boxed h (boolean input) v t → Prepared h (.boolean input) v t
  | array : Arrays.Constructs (some 1) (ds.map Objects.Value.primitive) (some o) →
      StringScripts.fresh h o = (v,t) → Prepared h (.array ds) v t
  | binding : h.extra.read name = some v → Prepared h (.binding name) v h

theorem prepared (ok : prepare h a = some (v,t)) : Prepared h a v t := by
  cases a with
  | literal => cases ok;exact .literal
  | numeric =>
    obtain ⟨d,val,wrapped⟩ := Assign.bind_some_iff.mp ok
    exact .numeric val (boxed wrapped)
  | boolean => exact .boolean (boxed ok)
  | array =>
    obtain ⟨o,ran,eq⟩ := StringCalls.constructed ok
    exact .array ran eq.symm
  | binding =>
    obtain ⟨_,found,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .binding found

theorem omitted_number :
    number none = some (.number .posZero) ∧
    number (some .undef) = some (.number .nan) := ⟨rfl,rfl⟩

theorem fresh_is_object (h : World) :
    let out := StringSplitOrder.invoke h .fresh
    Boxing.Executes StringCreation.boxes h .construct .undef
      ⟨.normal h.nodes.length,out.2,[]⟩ ∧ out.1 = .normal (.object h.nodes.length) :=
  ⟨Boxing.run_iff.mp rfl,rfl⟩

def initial : Frame := ⟨StringCreation.initial,[]⟩

def realm (f : Frame) : Strings.Creation.Realm State :=
  {StringCreation.realm with ops := StringSplitOrder.ops f.methods}

end JsProof.Test262.StringHint
