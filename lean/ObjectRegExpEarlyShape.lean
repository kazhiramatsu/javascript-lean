import ObjectRegExpEarlyEscape

/-! Exact spelling of the three /u syntax families. Every character
outside the distinguished form is inert in its grammar position. In
particular the decimal cases cannot hide a capturing parenthesis. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpEarlyEscape
open Values (Text)

inductive Shape where
  | escape (inClass : Bool) (digits : Text) (head : Nat) (tail : Text)
  | stray (head : Nat) (tail : Text)
  | quantified (pre : Text) (kind : Nat) (body : Text) (quantifier : Nat)

def Shape.pattern : Shape → Text
  | .escape b digits u tail =>
    let lead := if digits.isEmpty then [] else [92,117] ++ digits
    let body := lead ++ (92::u::tail)
    if b then 91::(body ++ [93]) else body
  | .stray u tail => u::tail
  | .quantified pre kind body q => pre ++ [40,63,kind] ++ body ++ [41,q]

def Shape.script (x : Shape) := 47::(x.pattern ++ [47,117])

def Shape.accepts : Shape → Bool
  | .escape _ digits u cs =>
    (digits.isEmpty || RegExpBadFixed.four digits) &&
    (alphabetic u || decimal u || u == 45) && cs.all payload
  | .stray u cs => [123,125,93].contains u && cs.all payload
  | .quantified pre kind body q =>
    pre.all bare && [61,33].contains kind && body.all bare && [42,43,63].contains q

def Shape.bad : Shape → Bool
  | .escape inClass _ u t => decide (EscapeFault inClass u t)
  | .stray .. | .quantified .. => true

inductive Fault : Shape → Prop where
  | escape : EscapeFault inClass c rest → Fault (.escape inClass prior c rest)
  | reserved : Fault (.stray a tail)
  | assertion : Fault (.quantified lead kind inside q)

theorem fault_iff : x.bad = true ↔ Fault x := by
  cases x with
  | escape =>
    constructor
    · exact fun yes => .escape (of_decide_eq_true yes)
    · intro hit;cases hit with | escape bad => exact decide_eq_true bad
  | stray => exact ⟨fun _ => .reserved,fun _ => rfl⟩
  | quantified => exact ⟨fun _ => .assertion,fun _ => rfl⟩

def escaped (inside : Bool) : Text → Option Shape
  | 92::117::a::b::c::d::92::u::tail => some (.escape inside [a,b,c,d] u tail)
  | 92::u::tail => some (.escape inside [] u tail)
  | _ => none

def guessBody (s : Text) : Option Shape := do
  match s with
  | [] => none
  | 91::cs => escaped true cs.dropLast
  | 92::cs => escaped false (92::cs)
  | c::cs =>
    if [123,125,93].contains c then return .stray c cs
    let pre := s.takeWhile bare
    let 40::63::kind::tail := s.drop pre.length | none
    let body := tail.takeWhile bare
    let [41,q] := tail.drop body.length | none
    return .quantified pre kind body q

end JsProof.Objects.RegExpEarlyEscape
