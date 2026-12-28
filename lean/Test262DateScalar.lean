import ObjectStringConversion
import Test262NumericText
import Test262DateSetterOracle

/-!
Use the primitive ToNumber codec, including StringNumericLiteral and
binary64 rounding. The Date projection accepts integral finite results
and collapses all non-finite results to invalid time. An omitted first
argument enters the call as an empty list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateValue
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open GeneratorMeta (unpack guarded)
open DateTable (Table Ready Invoked)
open DateRealm (Holds)

inductive Scalar where
  | missing
  | nullish
  | boolean (b : Bool)
  | text (s : Values.Text)
  | number (n : Int)
  deriving Lean.ToExpr

def Scalar.value : Scalar → V
  | .missing => .undef
  | .nullish => .primitive .null
  | .boolean b => .primitive (.flag b)
  | .text s => .primitive (.text s)
  | .number n => (Epoch.finite n).value

def codec : Strings.Codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩

def asEpoch (v : V) : Option Epoch := do
  let .normal n ← codec.asNumber v | none
  fromNumber n

def scalar : Coerce S := fun v w => (asEpoch v).map fun x => (.normal x,w)

def arguments : List Scalar → Option (List Epoch)
  | [] => some []
  | x::xs => do
    let n ← asEpoch x.value
    return n::(← arguments xs)

theorem converted {xs : List Scalar} {ns} (ok : arguments xs = some ns) (w : World S) :
    Converts scalar (xs.map Scalar.value) w (.normal ns) w ∧ xs.length = ns.length := by
  induction xs generalizing ns with
  | nil => cases ok; exact ⟨.done,rfl⟩
  | cons x xs ih =>
    rw [arguments] at ok
    obtain ⟨v,one,ok⟩ := unpack ok
    obtain ⟨vs,rest,ok⟩ := unpack ok
    cases ok
    obtain ⟨path,len⟩ := ih rest
    refine ⟨.more (n := v) ?_ path,congrArg Nat.succ len⟩
    rw [scalar,one]
    rfl

def inputs : List Scalar → List Scalar
  | [] => [.missing]
  | xs => xs

def primitive (m : Method) (e : Epoch) (xs : List Scalar) : Option Edit := do
  let ns ← arguments (inputs xs)
  guard (decide (ns.length ≤ m.arity))
  numericEdit m e ns

structure Applied (r : Table) (w : World S) (i : ObjectId) (m : Method)
    (xs : List Scalar) (out : Epoch) (t : World S) : Prop where
  path : Invoked r m w i
  execution : Update m scalar w i (xs.map Scalar.value) (.normal out) t
  frame : t.heap = w.heap

theorem applied {r : Table} {i : ObjectId} {w : World S} {m e xs a}
    (pre : Ready r w) (obj : Holds r.realm w i e)
    (ok : primitive m e xs = some a) :
    let t := a.after w i
    Applied r w i m xs a.result t ∧ Ready r t ∧ Holds r.realm t i (a.slot e) := by
  rw [primitive] at ok
  obtain ⟨ns,read,ok⟩ := unpack ok
  obtain ⟨_,bound,op⟩ := unpack ok
  obtain ⟨coerce,len⟩ := converted read w
  have form : supplied m (xs.map Scalar.value) = (inputs xs).map Scalar.value := by
    have eq : (if (xs.map Scalar.value).isEmpty then [Value.undef] else xs.map Scalar.value) =
        (inputs xs).map Scalar.value := by cases xs <;> rfl
    rw [supplied,eq]
    apply List.take_of_length_le
    rw [List.length_map,len]
    exact of_decide_eq_true (guarded bound)
  have use := calculated op
  obtain ⟨write,post,last⟩ := DateTable.wrote pre obj op
  refine ⟨⟨write.path,.normal obj.slot use.positive ?_ use.operation,write.frame⟩,post,last⟩
  rw [form]
  exact coerce

end JsProof.Test262.DateValue
