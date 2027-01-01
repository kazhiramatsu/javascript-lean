import JFlowCertificate

/-!
A mathematical result function for pure integer expressions. Its domain
is chosen by syntax. No successful evaluation, final state or trace is
required from the caller.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Integers
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

abbrev Answer := Except BinaryScript.Fault Int
abbrev InputsByName := String → Int
abbrev Code := Objects.Compound.Binary

def shift (x n : Int) : Int :=
  if n < 0 then x / (2 : Int)^n.natAbs else x * (2 : Int)^n.natAbs

def calculate (x y : Int) : Code → Answer
  | .add => .ok (x+y)
  | .sub => .ok (x-y)
  | .mul => .ok (x*y)
  | .div => if y = 0 then .error .rangeError else .ok (x.tdiv y)
  | .mod => if y = 0 then .error .rangeError else .ok (x.tmod y)
  | .ushr => .error .typeError
  | .shl => .ok (shift x y)
  | .shr => .ok (shift x (-y))
  | .band => .ok (BinaryScript.Big.band x y)
  | .bxor => .ok (BinaryScript.Big.bxor x y)
  | .bor => .ok (BinaryScript.Big.bor x y)
  | .exp => if y < 0 then .error .rangeError else .ok (x^y.toNat)

def signed (u : BinaryScript.Unary) (x : Int) : Answer :=
  match u with
  | .negative => .ok (-x)
  | .complement => .ok (BinaryScript.Big.complement x)
  | _ => .error .typeError

def step (v : Answer) (f : Int → Answer) : Answer :=
  match v with
  | .ok x => f x
  | .error err => .error err

def numberOf : Val → Option Int
  | .primitive (.big x) => some x
  | _ => none

def value (input : InputsByName) : ReadFormula.Term → Answer
  | .constant v _ => match numberOf v with
    | some x => .ok x
    | none => .error .typeError
  | .arg name => .ok (input name)
  | .parens a => value input a
  | .before j _ => Empty.elim j
  | @Formula.prefixOp _ _ _ tag _ a => step (value input a) (signed tag)
  | @Formula.arithmetic _ _ _ code _ a b =>
    step (value input a) fun x => step (value input b) fun y => calculate x y code
  | .choice isAnd a b =>
    step (value input a) fun x => if decide (x ≠ 0) = isAnd then value input b else .ok x

/-- A closed right operand can supply a static resource bound. -/
def literal : ReadFormula.Term → Option Int
  | .constant v _ => numberOf v
  | @Formula.prefixOp _ _ _ .negative _ a => (literal a).map Neg.neg
  | .parens a => literal a
  | _ => none

def fits (op : Code) (y : Int) : Bool :=
  match op with
  | .shl | .shr => decide (y.natAbs ≤ 4096)
  | .exp => decide (y < 0)
  | _ => true

def guardOp (op : Code) (b : ReadFormula.Term) : Bool :=
  match op with
  | .shl | .shr | .exp => (literal b).any (fits op)
  | _ => true

def allowed : ReadFormula.Term → Bool
  | .arg _ => true
  | .constant v _ => (numberOf v).isSome
  | .before j _ => Empty.elim j
  | .parens a | .prefixOp _ a => allowed a
  | @Formula.arithmetic _ _ _ code _ a b => (allowed a && allowed b) && guardOp code b
  | .choice _ a b => allowed a && allowed b

variable {input : InputsByName} {t : ReadFormula.Term} {x y : Int} {code : Code}

theorem static_value (ok : literal t = some y) : value input t = .ok y := by
  induction t generalizing y with
  | arg | arithmetic | choice => cases ok
  | before j => cases j
  | constant v sc =>
    cases sc with
    | int => cases ok; rfl
    | real => cases ok
  | parens a ih => exact ih ok
  | prefixOp pair a ih =>
    cases pair with
    | minus =>
      obtain ⟨z,read,rfl⟩ := Objects.Assign.map_some ok
      rw [value,ih read]
      rfl
    | plus | bits => cases ok


theorem permitted (ok : guardOp code t = true) (got : value input t = .ok y) :
    fits code y = true := by
  have closed (test : (literal t).any (fits code) = true) : fits code y = true := by
    cases lit : literal t with
    | none => rw [lit] at test; cases test
    | some z =>
      have eq := (static_value (input := input) lit).symm.trans got
      cases eq
      rwa [lit] at test
  cases code <;> first | rfl | exact closed ok

theorem run (fitsOp : fits code y = true) :
    BinaryScript.Big.run code x y = some (calculate x y code) := by
  cases code with
  | div | mod => rw [BinaryScript.Big.run,calculate]; split <;> rfl
  | exp =>
    have neg : y < 0 := of_decide_eq_true fitsOp
    rw [BinaryScript.Big.negative_exponent _ neg,calculate,ite_eq_left neg]
  | shl =>
    have n : y.natAbs ≤ 4096 := of_decide_eq_true fitsOp
    rw [BinaryScript.Big.run,BinaryScript.Big.shift,ite_eq_left n,calculate,shift]
    split <;> rfl
  | shr =>
    have n : y.natAbs ≤ 4096 := of_decide_eq_true fitsOp
    have n' : (-y).natAbs ≤ 4096 := (Int.natAbs_neg _).symm ▸ n
    rw [BinaryScript.Big.run,BinaryScript.Big.shift,ite_eq_left n',calculate,shift]
    split <;> rfl
  | _ => rfl

abbrev render (out : Answer) (h : BinaryScript.World) : BinaryScript.Step :=
  some (out.map big,h)

theorem applied (h : BinaryScript.World) (safe : fits code y = true) :
    BinaryScript.applyValues (.numeric code) (big x) (big y) h = render (calculate x y code) h := by
  have actual : BinaryScript.applyValues (.numeric code) (big x) (big y) h =
      (BinaryScript.Big.run code x y).map (fun r => (r.map big,h)) := by
    cases code <;> rfl
  rw [actual,run safe]
  rfl


variable {h : BinaryScript.World} {a b : BinaryScript.Expr} {p q : Answer}

theorem applyPrefix {op : Unary} {tag : BinaryScript.Unary} (pair : Prefix op tag)
    (hit : BinaryScript.evaluate true a h = render p h) :
    BinaryScript.evaluate true (.unary tag a) h = render (step p (signed tag)) h := by
  rw [prefix_forward pair,hit]
  cases p <;> cases pair <;> rfl

theorem pairwise (left : BinaryScript.evaluate true a h = render p h)
    (right : BinaryScript.evaluate true b h = render q h)
    (bound : ∀ i, q = .ok i → fits code i = true) :
    BinaryScript.evaluate true (.binary (.numeric code) a b) h =
      render (step p fun i => step q fun j => calculate i j code) h := by
  rw [BinaryScript.evaluate,BinaryScript.binary,left]
  cases p with
  | error => rfl
  | ok i =>
    change BinaryScript.forward (BinaryScript.evaluate true b h)
      (fun v w => BinaryScript.applyValues (.numeric code) (big i) v w) = _
    rw [right]
    cases q with
    | error => rfl
    | ok j => exact applied h (bound j rfl)

theorem branch (isAnd : Bool) (left : BinaryScript.evaluate true a h = render p h)
    (right : BinaryScript.evaluate true b h = render q h) :
    BinaryScript.evaluate true (.binary (if isAnd then .and else .or) a b) h =
      render (step p fun i => if decide (i ≠ 0) = isAnd then q else .ok i) h := by
  rw [BinaryScript.evaluate]
  cases p with
  | error => cases isAnd <;> simp only [Bool.false_eq_true,↓reduceIte] <;> rw [BinaryScript.binary,left] <;> rfl
  | ok i =>
    have test : ObjectBox.truth (big i) = decide (i ≠ 0) := rfl
    cases isAnd <;> simp only [Bool.false_eq_true,↓reduceIte] <;> rw [BinaryScript.binary,left] <;>
      dsimp only [render,Except.map,BinaryScript.forward,step] <;>
      rw [test] <;> cases decide (i ≠ 0) <;> first | exact right | rfl

def Reads (h : BinaryScript.World) (input : InputsByName) (t : ReadFormula.Term) :=
  ∀ key ∈ Certificate.names t, BinaryScript.lookup h key = some (big (input key))

theorem equality (legal : allowed t = true) (read : Reads h input t) :
    BinaryScript.evaluate true (replay id t) h = render (value input t) h := by
  induction t with
  | constant v sc =>
    cases sc with
    | int => rfl
    | real => cases legal
  | arg key =>
    change BinaryScript.reference h key = _
    rw [BinaryScript.reference,read key (.head _)]
    rfl
  | before j => cases j
  | parens _ ih => exact ih legal read
  | prefixOp pair _ ih => exact applyPrefix pair (ih legal read)
  | arithmetic pair _ _ l r =>
    obtain ⟨both,guarded⟩ := Bool.and_eq_true_iff.mp legal
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp both
    exact pairwise (l one (fun _ i => read _ (List.mem_append_left _ i)))
      (r two (fun _ i => read _ (List.mem_append_right _ i))) (fun _ y => permitted guarded y)
  | choice isAnd _ _ l r =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp legal
    exact branch isAnd (l one (fun _ i => read _ (List.mem_append_left _ i)))
      (r two (fun _ i => read _ (List.mem_append_right _ i)))

end JsProof.JSCert.FlowBridge.Integers
