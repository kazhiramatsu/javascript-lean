import JBase
import ObjectDescriptor
import NumberOrder
import Test262Decimal
namespace JsProof.JSCert.Concrete
open Objects Objects.Properties Values
set_option maxHeartbeats 4000000
inductive T where
  | val (v : Objects.Value)
  | z (i : Int)
  | attr (d : Descriptor)
  | fields (f : Fields)
  | obj (o : Object)
  | node (tag : String) (args : List T)
  | fault (name : String)
  deriving Inhabited

/- Lean derives a partial, opaque comparison for nested inductives. Give
the kernel the same structural comparison used in execution. In particular
a failed comparison must not be assumed to exclude an exception handler. -/
mutual
  def T.same : T → T → Bool
    | .val a, .val b => decide (a = b)
    | .z a, .z b => decide (a = b)
    | .attr a, .attr b => decide (a = b)
    | .fields a, .fields b => decide (a = b)
    | .obj a, .obj b => decide (a = b)
    | .node k xs, .node l ys => decide (k = l) && T.sameList xs ys
    | .fault a, .fault b => decide (a = b)
    | _, _ => false
  termination_by structural x _ => x

  def T.sameList : List T → List T → Bool
    | [], [] => true
    | a::xs, b::ys => T.same a b && T.sameList xs ys
    | _, _ => false
  termination_by structural xs _ => xs
end

instance : BEq T := ⟨T.same⟩

mutual
  theorem T.same_iff (a b : T) : T.same a b = true ↔ a = b := by
    cases a <;> cases b <;> simp only [T.same,decide_eq_true_eq,Bool.and_eq_true,
      T.sameList_iff,T.val.injEq,T.z.injEq,T.attr.injEq,T.fields.injEq,T.obj.injEq,
      T.node.injEq,T.fault.injEq,Bool.false_eq_true,reduceCtorEq]
  termination_by structural a

  theorem T.sameList_iff (xs ys : List T) : T.sameList xs ys = true ↔ xs = ys := by
    cases xs <;> cases ys <;> simp only [T.sameList,T.same_iff,T.sameList_iff,
      Bool.and_eq_true,List.cons.injEq,Bool.false_eq_true,reduceCtorEq]
  termination_by structural xs
end

theorem T.beq_iff (a b : T) : (a == b) = true ↔ a = b := same_iff a b

def atom (k : String) := T.node k []
def flag (b : Bool) := T.val (.primitive (.flag b))
def yes := flag true
def no := flag false
def undef := T.val .undef
def nullV := T.val (.primitive .null)
def num (n : Number) := T.val (.primitive (.number n))
def units (s : List Nat) := T.val (.primitive (.text s))
def text (s : String) := units (s.toList.flatMap fun c =>
  let n := c.toNat
  if n < 65536 then [n] else [55296+(n-65536)/1024,56320+(n-65536)%1024])
def loc (i : Nat) := T.val (.object i)
def nilV := atom "list"
def ls := T.node "list"
def pair (x y : T) := T.node "," [x,y]
def present (x : T) := T.node "Some" [x]
def absent := atom "None"
def T.tag : T → String
  | .node k _ => k
  | _ => ""
def T.args : T → List T
  | .node _ xs => xs
  | _ => []
def T.atN (t : T) (i : Nat) := t.args[i]?.getD (.fault "index")
def T.orElseV (t d : T) := if t == absent then d else t.atN 0
def T.ok : T → Bool
  | .fault _ => false
  | .node _ xs => xs.all T.ok
  | _ => true
def T.ty : T → String
  | .val (.primitive .undef) => "undef"
  | .val (.primitive .null) => "null"
  | .val (.primitive (.flag _)) => "bool"
  | .val (.primitive (.number _)) => "number"
  | .val (.primitive (.text _)) => "string"
  | .val (.object _) => "object"
  | _ => ""
def T.bool? : T → Option Bool
  | .val (.primitive (.flag b)) => some b
  | _ => none
def T.value? : T → Option Objects.Value
  | .val v => some v
  | _ => none
def T.acc? : T → Option (Option Nat)
  | .val (.object i) => some (some i)
  | .val (.primitive .undef) => some none
  | _ => none
def acc (i : Option Nat) := (i.map loc).getD undef
def opt {α : Type} (f : α → T) (a : Option α) := (a.map (fun x => present (f x))).getD absent
def readOpt {α : Type} (f : T → Option α) (x : T) : Option (Option α) :=
  if x == absent then some none else (f (x.atN 0)).map some
def T.replaceAt (t : T) (i : Nat) (v : T) := T.node t.tag (t.args.set i v)
def getKey (m k : T) (d := absent) := ((m.args.find? (fun p => p.atN 0 == k)).map (fun p => p.atN 1)).getD d
def removeKey (m k : T) := ls (m.args.filter fun p => p.atN 0 != k)
def putKey (m k v : T) := ls (pair k v :: (removeKey m k).args)
end JsProof.JSCert.Concrete
