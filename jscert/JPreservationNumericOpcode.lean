import JPreservationNumericCast

/-!
Exactly the arithmetic operators dispatched by puremath_op, and the
strictly-less-than comparison. Internal operation selection follows
the guards in JsPrettyRules and JSRef.get_puremath_op. In particular
addition has a separate coercion path and is deliberately excluded.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

variable {f : E .t_math} {tag : E .t_binary_op} {swap neg : E .t_bool}

inductive Opcode where
  | mul | div | mod | sub | lt

def Opcode.name : Opcode → String
  | .mul => "mult"
  | .div => "div"
  | .mod => "mod"
  | .sub => "sub"
  | .lt => "lt"

def Opcode.raw (k : Opcode) := atom ("binary_op_" ++ k.name)

theorem Opcode.member (k : Opcode) :
    k.name ∈ maths ++ bitFns ++ shifts ++ ["lt","gt","le","ge","and","or"] := by
  cases k <;> decide

def Opcode.term (k : Opcode) : E .t_binary_op := ⟨k.raw,.binop k.name k.member⟩

theorem Opcode.source (k : Opcode) : Source .t_binary_op k.raw := .binary k.member

theorem Opcode.distinct {name : String} (k : Opcode)
    (other : name ∈ ["binary_op_add","binary_op_coma","binary_op_in","binary_op_instanceof",
      "binary_op_equal","binary_op_disequal","binary_op_strict_equal","binary_op_strict_disequal"])
    (rt : route name 0 = some (name,0,"node")) :
    op {} name [] ≠ k.raw := by
  intro eq
  have identified := (unwrap rt eq).1
  rw [identified] at other
  have invalid : ("binary_op_" ++ k.name) ∉ ["binary_op_add","binary_op_coma","binary_op_in",
      "binary_op_instanceof","binary_op_equal","binary_op_disequal","binary_op_strict_equal",
      "binary_op_strict_disequal"] := by cases k <;> decide
  exact invalid other

theorem guard_bits {name : String} {args : List T} {check : Bool}
    (rt : route name args.length = some (name,args.length,"compute"))
    (raw : compute {} name args = some (flag check)) (hit : op {} name args = yes) :
    args.all T.ok = true ∧ check = true := by
  have ok := inputs (show (op {} name args).ok = true by rw [hit]; exact Branch.boolean_clean true)
  have same := (compute_eq rt ok raw).symm.trans hit
  exact ⟨ok,Datum.flag.inj (Objects.Value.primitive.inj (T.val.inj same))⟩

variable {k : Opcode}

theorem matched {ops : List String} (h : opMatches k.raw a ops = true) :
    k.name ∈ ops ∧ a.tag = k.name := by
  obtain ⟨allowed,eq⟩ := Bool.and_eq_true_iff.mp h
  have same : k.name = a.tag := (String.append_right_inj "binary_op_").mp (beq_iff_eq.mp eq)
  exact ⟨same.symm ▸ List.contains_iff_mem.mp allowed,same.symm⟩

theorem arithmetic (eq : tag.val = k.raw) (hit : holds (F.puremath_op_2 tag f)) :
    k.name ∈ maths ∧ f.val.ok = true ∧ f.val.tag = k.name := by
  change op {} "puremath_op" [tag.val,f.val] = yes at hit
  rw [eq] at hit
  obtain ⟨ok,h⟩ := guard_bits (check := opMatches k.raw f.val maths) r452 rfl hit
  exact ⟨(matched h).1,(by simpa only [List.all_cons,List.all_nil,Bool.and_true] using
    (Bool.and_eq_true_iff.mp ok).2),(matched h).2⟩

theorem not_shift {b : E .t_bool} {m : E .t_bits} (eq : tag.val = k.raw)
    (hit : holds (F.shift_op_3 tag b m)) : False := by
  change op {} "shift_op" [tag.val,b.val,m.val] = yes at hit
  rw [eq] at hit
  have test := (guard_bits (check := opMatches k.raw m.val shifts &&
    b.val == flag (m.val.tag == "unsigned_right_shift")) r487 rfl hit).2
  exact (show k.name ∉ shifts by cases k <;> decide) (matched (Bool.and_eq_true_iff.mp test).1).1

theorem not_bitwise {m : E .t_bits} (eq : tag.val = k.raw)
    (hit : holds (F.bitwise_op_2 tag m)) : False := by
  change op {} "bitwise_op" [tag.val,m.val] = yes at hit
  rw [eq] at hit
  have test := (guard_bits (check := opMatches k.raw m.val bitFns) r120 rfl hit).2
  exact (show k.name ∉ bitFns by cases k <;> decide) (matched test).1

theorem comparison (eq : tag.val = k.raw) (hit : holds (F.inequality_op_3 tag swap neg)) :
    k = .lt ∧ swap.val = no ∧ neg.val = no := by
  change op {} "inequality_op" [tag.val,swap.val,neg.val] = yes at hit
  rw [eq] at hit
  have test := (guard_bits (check :=
    ["binary_op_lt","binary_op_gt","binary_op_le","binary_op_ge"].contains k.raw.tag &&
    swap.val == flag (["binary_op_gt","binary_op_le"].contains k.raw.tag) &&
    neg.val == flag (["binary_op_le","binary_op_ge"].contains k.raw.tag)) r297 rfl hit).2
  simp only [Bool.and_eq_true,T.beq_iff] at test
  obtain ⟨⟨known,swapped⟩,negative⟩ := test
  cases k <;> first | cases known | exact ⟨rfl,swapped,negative⟩
  exact ⟨rfl,swapped,negative⟩

end JsProof.JSCert.Typed.Invariant.Numeric
