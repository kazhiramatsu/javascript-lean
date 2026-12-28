import Test262DescriptorViewSyntax

/-! Project only static, non-indexed names. None of the array
length, string index, function restriction, time, numeric conversion
or intrinsic method cases may take the ordinary path. Global this
may only expose the six descriptor field names, disjoint from Script declarations.
A for-in receiver must have an unchanging ordinary literal binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DescriptorView
open Objects
open Values (Text)
open DescriptorScripts (freshField ordinaryName Statement Body Action)
open Assignments (ascii)

private def omitted : Nat → List String
  | 69 => ["E"]
  | 76 => ["LN2","LN10","LOG2E","LOG10E"]
  | 80 => ["PI"]
  | 83 => ["SQRT2","SQRT1_2"]
  | 97 => ["abs","acos","acosh","apply","arguments","asin","asinh","atan","atan2","atanh"]
  | 98 => ["bind"]
  | 99 => ["call","callee","caller","cause","cbrt","ceil","clz32","cos","cosh"]
  | 101 => ["exp","expm1"]
  | 102 => ["f16round","floor","fround"]
  | 104 => ["hypot"]
  | 105 => ["imul","isRawJSON"]
  | 108 => ["log","log10","log1p","log2"]
  | 109 => ["max","min"]
  | 112 => ["parse","pow","prototype"]
  | 114 => ["random","rawJSON","round"]
  | 115 => ["sign","sin","sinh","sqrt","stack","stringify","sumPrecise"]
  | 116 => ["tan","tanh","trunc"]
  | _ => []

def visible : Text → Bool
  | [] => false
  | c :: cs =>
    let s := c :: cs
    ((65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95 || c == 36) &&
    ordinaryName s && freshField s && !(omitted c).any (fun n => ascii n == s)

def descriptorName (s : Text) :=
  Objects.Properties.order.any fun f => ascii f.spelling == s

def key : Term → Bool
  | .scalar (.constant (.text s)) => visible s
  | _ => false

def globalField : Term → Bool
  | .scalar (.constant (.text s)) => descriptorName s
  | _ => false

def loopNames : Statement → List String
  | .enumerate _ x .. => [x]
  | _ => []

def disjoint : Statement → Bool
  | .declare name _ => !descriptorName (ascii name)
  | .enumerate x _ _ _ => !descriptorName (ascii x)
  | _ => true

def usesHelper : Statement → Bool
  | .verify .. | .probe .. => true
  | _ => false

structure Scope where
  loops : List String
  globals : Bool
  sharedRoot : Bool

def scope (p : List Statement) : Scope :=
  ⟨p.flatMap loopNames,p.all disjoint,!(p.any usesHelper)⟩

def body (a : Scope) : Body → Bool
  | .observe _ name | .store _ name => visible name
  | .increment x | .write x => !a.loops.contains x
  | .opaqueFunction => false
  | _ => true

def namesOnly : Term → Bool
  | .literal => true
  | .field p _ _ => namesOnly p
  | _ => false

def singleton (a : Scope) : Term → Bool
  | .name "#this" => a.globals
  | _ => false

def valid (a : Scope) : Term → Bool
  | .scalar _ | .literal | .actuals [] => true
  | .name x => x != "#this" && (a.sharedRoot || x != Family.object.target)
  | .instance x => families.any (fun f => f.owner == x)
  | .closure b => body a b
  | .field p k v => visible k && valid a p && valid a v
  | .member b k => key k && (valid a b || (singleton a b && globalField k))
  | .apply (.define _) b k v =>
    valid a b && key k && (valid a v || singleton a v)
  | .apply .defineMany b values _ => namesOnly values && valid a b && valid a values
  | .apply .descriptor b k _ | .apply .own b k _ | .apply .enumerable b k _ =>
    key k && valid a b
  | .equal _ x y | .logicalAnd x y => valid a x && valid a y
  | .negative x | .typeOf x => valid a x
  | _ => false

def allowedAction (a : Scope) : Action → Bool
  | .evaluate x => valid a x
  | .write b k v => key k && valid a v && (valid a b || (singleton a b && globalField k))
  | .delete b k => key k && valid a b

def allowed (a : Scope) : Statement → Bool
  | .declare _ none => true
  | .declare name (some v) => valid a v && (!a.loops.contains name || namesOnly v)
  | .assign name v => !a.loops.contains name && valid a v
  | .act c | .invocation _ _ _ c | .caught _ c => allowedAction a c
  | .check x => valid a x
  | .same _ left right => valid a left && valid a right
  | .deleteTest b k _ => valid a b && key k
  | .verify b k v _ => valid a b && key k && valid a v
  | .probe _ b k v none => valid a b && key k && valid a v
  | .probe _ _ _ _ (some _) => false
  | .enumerate x _ name flag =>
    visible name && !a.loops.contains x && !a.loops.contains flag

theorem all_fields (k : Objects.Properties.Field) : visible (ascii k.spelling) = true ∧
    descriptorName (ascii k.spelling) = true := by cases k <;> exact ⟨rfl,rfl⟩

theorem different (x y : Nat) (ne : x ≠ y) : (x == y) = false := by
  cases eq : x == y with
  | false => rfl
  | true => exact False.elim (ne (Nat.eq_of_beq_eq_true eq))

theorem index_hidden (a : Nat) (ds : Text) (lo : 48 ≤ a) (hi : a ≤ 57) :
    visible (a :: ds) = false := by
  have left : ¬ 65 ≤ a := Nat.not_le_of_lt (Nat.lt_of_le_of_lt hi (by decide))
  have right : ¬ 97 ≤ a := Nat.not_le_of_lt (Nat.lt_of_le_of_lt hi (by decide))
  have under : (a == 95) = false := different _ _
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt hi (by decide)))
  have dollar : (a == 36) = false := different _ _
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) lo))
  rw [visible,decide_eq_false left,decide_eq_false right,under,dollar];rfl

end JsProof.Test262.DescriptorView
