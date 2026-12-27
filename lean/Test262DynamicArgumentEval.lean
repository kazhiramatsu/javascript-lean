import Test262DynamicArgumentConvert

/-!
Side effects of a property or local assignment survive evaluation of the argument. Every other case is a read or construction of a temporary. Branches return the selected operand. An unsupported value fails closed. The tag function reads the first cooked component of a single, raw ASCII template with no escapes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Values

-- Comma left operands here are side-effect-free integer literals only.
def sequence {α : Type} (last : α) : List Nat → α
  | [] => last
  | _ :: xs => sequence last xs

theorem sequence_last {α : Type} (last : α) (xs : List Nat) : sequence last xs = last := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

def invoke : Nat → Value → Option Value
  | 0,v => some v
  | n+1,.thunk result => invoke n result
  | _+1,_ => none

def selectText (field : Option Field) (v : Value) : Option Text :=
  match field,v with
  | none,.scalar (.text t) => some t
  | some (.named x),.record o => readData o x
  | some (.index xs i),.pair a b =>
    match sequence i xs with
    | 0 => some a
    | 1 => some b
    | _ => none
  | _,_ => none

-- !0 is true. ToInt32(true) = 1, the bitwise complement is -2,
-- and unary minus then plus give 2. typeof gives a string. void
-- yields a non-reference, so delete succeeds without a property write.
def removeValue : Datum :=
  let flag := !(Datum.number Number.posZero).truth
  let input : Int := if flag then 1 else 0
  let complemented := -input - 1
  let number := Number.ofInt (-complemented)
  let kind := (ModuleLive.V.scalar (.number number)).typeName
  let discard : String → Datum := fun _ => .undef
  let deleteNonReference : Datum → Datum := fun _ => .flag true
  deleteNonReference (discard kind)

theorem removed : removeValue = .flag true := rfl

def Test.eval (s : State) : Test → Option Datum
  | .bool b => some (.flag b)
  | .name x => do return .text (← s.text x)
  | .removeValue => some DynamicArgument.removeValue

def logical (s : State) (stop : Bool) (first : Test) (other : String) : Option Text := do
  let d ← first.eval s
  if d.truth = stop then
    let .text text := d | none
    return text
  else s.text other

theorem short_left (s : State) {x : String} {text : Text} (h : s.text x = some text)
    (other : String) :
    logical s (Datum.text text).truth (.name x) other = some text := by
  rw [logical,Test.eval,h]
  change (if (Datum.text text).truth = (Datum.text text).truth then some text else _) = _
  rw [ite_eq_left rfl]

theorem short_right (s : State) {first : Test} {d : Datum} (h : first.eval s = some d)
    (other : String) : logical s (!d.truth) first other = s.text other := by
  rw [logical,h]
  dsimp only [Bind.bind,Option.bind]
  rw [ite_eq_right (show d.truth ≠ !d.truth by cases d.truth <;> decide)]

def choose (s : State) (test : Test) (yes no : String) : Option Text := do
  let d ← test.eval s
  s.text (if d.truth then yes else no)

theorem selected (s : State) {test : Test} {d : Datum} (h : test.eval s = some d)
    (yes no : String) : choose s test yes no = s.text (if d.truth then yes else no) := by
  rw [choose,h]; rfl

def Expr.eval (s : State) (strict : Bool) : Expr → Option (Operand × State)
  | .path x calls field => do
    let c ← s.find x
    let value ← invoke calls c.value
    return (.text (← selectText field value),s)
  | .literal xs text => some (.text (sequence text xs),s)
  | .append left right => do
    let a ← s.text left
    let b ← s.text right
    return (.text (a ++ b),s)
  | .logical stop first other => do return (.text (← DynamicArgument.logical s stop first other),s)
  | .branch test yes no => do return (.text (← choose s test yes no),s)
  | .assign place concat x => do
    let (value,t) ← place.evaluate s strict concat x
    return (.text value,t)
  | .array none => some (.array none,s)
  | .array (some x) => do return (.array (some (← s.text x)),s)
  | .object method => some (.object .base method,s)
  | .arrow => some (.object .function none,s)
  | .tagged tag text => do
    let some ⟨_,.tag⟩ := s.find tag | none
    let (.normal (.primitive (.text first)),_) ←
      read (projection s (.array (some text))) 0 (key "0") | none
    return (.text first,s)

theorem assigned_argument {s t strict place concat rhs text}
    (ok : Place.evaluate s strict place concat rhs = some (text,t)) :
    Expr.eval s strict (.assign place concat rhs) = some (.text text,t) := by
  rw [Expr.eval,ok]; rfl

end JsProof.Test262.DynamicArgument
